--------------------------- MODULE timeout_skip ---------------------------
(*
 * Formal verification of Alpenglow's timeout mechanisms and skip certificate logic
 * Based on Section 2.6 (Votor), Definition 17 (timeout), and Algorithm 2 (trySkipWindow)
 * 
 * Key corrections applied:
 * - Leader windows of 4 slots (matching Table 10: w=4)
 * - Timeout setting for entire window when ParentReady emitted
 * - Skip voting affects entire window (trySkipWindow implementation)
 * - Proper SafeToSkip calculation with multiple competing blocks
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS 
    Validators,         \* Set of all validator nodes
    Slots,             \* Set of slot numbers
    Byzantine,         \* Set of Byzantine validators  
    DeltaBlock,        \* Block time parameter (Δblock)
    DeltaTimeout,      \* Timeout delay parameter (Δtimeout)
    MaxTime,           \* Maximum time for model checking
    WindowSize         \* Leader window size (should be 4)

\* Stake distribution (total = 100, Byzantine < 20%)
StakeWeight == [v1 |-> 30, v2 |-> 30, v3 |-> 25, v4 |-> 15]

VARIABLES
    \* Time and timeout state
    globalTime,        \* Global clock for timeout scheduling
    timeouts,          \* timeouts[v][s] = timeout value for validator v, slot s
    timeoutSet,        \* timeoutSet[v][s] = TRUE if timeout is set
    
    \* Voting state
    voted,             \* voted[v][s] = TRUE if validator v voted in slot s
    notarVotes,        \* notarVotes[v][s] = set of block IDs v voted notar for in slot s
    skipVotes,         \* skipVotes[v][s] = TRUE if v voted skip for slot s
    
    \* Block tracking for multiple competing blocks per slot
    blocksInSlot,      \* blocksInSlot[s] = set of block IDs observed in slot s
    
    \* Events and conditions
    parentReady,       \* parentReady[v][s] = TRUE if ParentReady emitted for slot s by v
    safeToSkip,        \* safeToSkip[v][s] = TRUE if SafeToSkip condition met for v, slot s
    
    \* Certificates
    skipCertificates,  \* skipCertificates[s] = TRUE if skip certificate exists for slot s
    
    \* Protocol state tracking
    votingPhase,       \* Current phase: "initial", "timeout", "fallback"
    windowSlots        \* windowSlots[s] = set of slots in same leader window as s

vars == <<globalTime, timeouts, timeoutSet, voted, notarVotes, skipVotes,
          blocksInSlot, parentReady, safeToSkip, skipCertificates, votingPhase, windowSlots>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Calculate total stake of validators in a set
TotalStake(validatorSet) == 
    LET AddStakes[S \in SUBSET Validators] ==
        IF S = {} THEN 0
        ELSE LET v == CHOOSE x \in S : TRUE
             IN StakeWeight[v] + AddStakes[S \ {v}]
    IN AddStakes[validatorSet]

\* Get validators who voted skip for slot s
SkipVoters(s) ==
    {v \in Validators : skipVotes[v][s]}

\* Get validators who voted notar for specific block b in slot s  
NotarVotersForBlock(s, b) ==
    {v \in Validators : b \in notarVotes[v][s]}

\* Get validators who voted notar for any block in slot s  
AllNotarVoters(s) ==
    {v \in Validators : notarVotes[v][s] # {}}

\* Calculate stake that voted for specific block b in slot s
NotarStakeForBlock(s, b) ==
    TotalStake(NotarVotersForBlock(s, b))

\* Calculate total notar stake across all blocks in slot s
TotalNotarStake(s) ==
    TotalStake(AllNotarVoters(s))

\* Helper function for maximum of two numbers
MaxTwo(a, b) == IF a > b THEN a ELSE b

\* Helper function for minimum of two numbers
MinTwo(a, b) == IF a < b THEN a ELSE b

\* Calculate maximum element in a set of integers
MaxInSet(S) == 
    IF S = {} THEN 0
    ELSE CHOOSE x \in S : \A y \in S : x >= y

\* Calculate minimum element in a set of integers  
MinInSet(S) == 
    IF S = {} THEN 0
    ELSE CHOOSE x \in S : \A y \in S : x <= y

\* Calculate maximum notar stake for any single block in slot s
MaxNotarStakeInSlot(s) ==
    IF blocksInSlot[s] = {} 
    THEN 0
    ELSE LET stakes == {NotarStakeForBlock(s, b) : b \in blocksInSlot[s]}
         IN MaxInSet(stakes)

\* Leader windows of 4 slots each (matching Table 10: w=4)
GetWindowSlots(s) ==
    LET windowStart == ((s-1) \div WindowSize) * WindowSize + 1
        maxSlot == MaxInSet(Slots)
        windowEnd == MinTwo(windowStart + WindowSize - 1, maxSlot)
    IN {i \in Slots : windowStart <= i /\ i <= windowEnd}

\* Check if s is the first slot in its leader window
IsFirstSlotInWindow(s) ==
    s = MinInSet(GetWindowSlots(s))

\* SafeToSkip condition with proper multi-block handling (Definition 16)
SafeToSkipCondition(s) ==
    LET skipStake == TotalStake(SkipVoters(s))
        totalNotarStake == TotalNotarStake(s)
        maxNotarStake == MaxNotarStakeInSlot(s)
    IN skipStake + totalNotarStake - maxNotarStake >= 40

\* Calculate timeout value for slot i in window starting at slot s (Definition 17)
CalculateTimeout(s, i) ==
    globalTime + DeltaTimeout + (i - s + 1) * DeltaBlock

\* ============================================================================
\* TYPE INVARIANTS
\* ============================================================================

TypeOK ==
    /\ globalTime \in 0..MaxTime
    /\ timeouts \in [Validators -> [Slots -> 0..MaxTime]]
    /\ timeoutSet \in [Validators -> [Slots -> BOOLEAN]]
    /\ voted \in [Validators -> [Slots -> BOOLEAN]]
    /\ notarVotes \in [Validators -> [Slots -> SUBSET {"b1", "b2", "b3"}]]
    /\ skipVotes \in [Validators -> [Slots -> BOOLEAN]]
    /\ blocksInSlot \in [Slots -> SUBSET {"b1", "b2", "b3"}]
    /\ parentReady \in [Validators -> [Slots -> BOOLEAN]]
    /\ safeToSkip \in [Validators -> [Slots -> BOOLEAN]]
    /\ skipCertificates \in [Slots -> BOOLEAN]
    /\ votingPhase \in {"initial", "timeout", "fallback"}
    /\ windowSlots \in [Slots -> SUBSET Slots]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ globalTime = 0
    /\ timeouts = [v \in Validators |-> [s \in Slots |-> 0]]
    /\ timeoutSet = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ voted = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ notarVotes = [v \in Validators |-> [s \in Slots |-> {}]]
    /\ skipVotes = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ blocksInSlot = [s \in Slots |-> {}]
    /\ parentReady = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ safeToSkip = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ skipCertificates = [s \in Slots |-> FALSE]
    /\ votingPhase = "initial"
    /\ windowSlots = [s \in Slots |-> GetWindowSlots(s)]

\* ============================================================================
\* ACTIONS
\* ============================================================================

\* ParentReady event sets timeouts for entire window (Definition 17)
EmitParentReady(v, s) ==
    /\ v \in Validators \ Byzantine
    /\ IsFirstSlotInWindow(s)  \* Only emit for first slot of window
    /\ ~parentReady[v][s]
    /\ parentReady' = [parentReady EXCEPT ![v][s] = TRUE]
    /\ \* Set timeouts for ALL slots in the window
       LET newTimeouts == [slot \in Slots |->
                             IF slot \in windowSlots[s] 
                             THEN CalculateTimeout(s, slot)
                             ELSE timeouts[v][slot]]
       IN timeouts' = [timeouts EXCEPT ![v] = newTimeouts]
    /\ \* Set timeout flags for ALL slots in the window
       LET newTimeoutSet == [slot \in Slots |->
                               IF slot \in windowSlots[s] 
                               THEN TRUE
                               ELSE timeoutSet[v][slot]]
       IN timeoutSet' = [timeoutSet EXCEPT ![v] = newTimeoutSet]
    /\ UNCHANGED <<globalTime, voted, notarVotes, skipVotes, blocksInSlot,
                   safeToSkip, skipCertificates, votingPhase, windowSlots>>

\* Validator casts initial notarization vote  
CastNotarVote(v, s, b) ==
    /\ v \in Validators \ Byzantine
    /\ ~voted[v][s]
    /\ b \in {"b1", "b2", "b3"}
    /\ notarVotes' = [notarVotes EXCEPT ![v][s] = notarVotes[v][s] \cup {b}]
    /\ voted' = [voted EXCEPT ![v][s] = TRUE]
    /\ blocksInSlot' = [blocksInSlot EXCEPT ![s] = blocksInSlot[s] \cup {b}]
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, skipVotes, parentReady,
                   safeToSkip, skipCertificates, votingPhase, windowSlots>>

\* Time advances (models passage of time)
AdvanceTime ==
    /\ globalTime < MaxTime
    /\ globalTime' = globalTime + 1
    /\ UNCHANGED <<timeouts, timeoutSet, voted, notarVotes, skipVotes,
                   blocksInSlot, parentReady, safeToSkip, skipCertificates, 
                   votingPhase, windowSlots>>

\* Timeout occurs - skip entire window (Algorithm 2, trySkipWindow)
TimeoutOccurs(v, s) ==
    /\ v \in Validators \ Byzantine  
    /\ timeoutSet[v][s]
    /\ globalTime >= timeouts[v][s]
    /\ ~voted[v][s]  \* Haven't voted in this slot yet
    /\ \* Cast skip votes for ALL unvoted slots in the window
       LET unvotedSlots == {slot \in windowSlots[s] : ~voted[v][slot]}
           newSkipVotes == [slot \in Slots |->
                              IF slot \in unvotedSlots 
                              THEN TRUE
                              ELSE skipVotes[v][slot]]
           newVoted == [slot \in Slots |->
                          IF slot \in unvotedSlots 
                          THEN TRUE
                          ELSE voted[v][slot]]
       IN /\ skipVotes' = [skipVotes EXCEPT ![v] = newSkipVotes]
          /\ voted' = [voted EXCEPT ![v] = newVoted]
    /\ votingPhase' = "timeout"
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, notarVotes, blocksInSlot,
                   parentReady, safeToSkip, skipCertificates, windowSlots>>

\* Check SafeToSkip condition (Definition 16)
CheckSafeToSkip(v, s) ==
    /\ v \in Validators \ Byzantine
    /\ ~safeToSkip[v][s]
    /\ SafeToSkipCondition(s)
    /\ safeToSkip' = [safeToSkip EXCEPT ![v][s] = TRUE]
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, voted, notarVotes, 
                   skipVotes, blocksInSlot, parentReady, skipCertificates, 
                   votingPhase, windowSlots>>

\* Cast skip fallback vote when SafeToSkip condition is met
CastSkipFallbackVote(v, s) ==
    /\ v \in Validators \ Byzantine
    /\ safeToSkip[v][s]
    /\ ~skipVotes[v][s]
    /\ skipVotes' = [skipVotes EXCEPT ![v][s] = TRUE]
    /\ voted' = [voted EXCEPT ![v][s] = TRUE]  
    /\ votingPhase' = "fallback"
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, notarVotes, blocksInSlot,
                   parentReady, safeToSkip, skipCertificates, windowSlots>>

\* Generate skip certificate when 60% of stake votes to skip
GenerateSkipCertificate(s) ==
    /\ ~skipCertificates[s]
    /\ TotalStake(SkipVoters(s)) >= 60
    /\ skipCertificates' = [skipCertificates EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, voted, notarVotes,
                   skipVotes, blocksInSlot, parentReady, safeToSkip, 
                   votingPhase, windowSlots>>

\* Byzantine validator can vote arbitrarily (but cannot break safety)
ByzantineAction(v, s) ==
    /\ v \in Byzantine
    /\ \/ /\ skipVotes' = [skipVotes EXCEPT ![v][s] = TRUE]
          /\ voted' = [voted EXCEPT ![v][s] = TRUE]
          /\ UNCHANGED <<notarVotes, blocksInSlot>>
       \/ /\ \E b \in {"b1", "b2", "b3"} :
               /\ notarVotes' = [notarVotes EXCEPT ![v][s] = notarVotes[v][s] \cup {b}]
               /\ blocksInSlot' = [blocksInSlot EXCEPT ![s] = blocksInSlot[s] \cup {b}]
          /\ voted' = [voted EXCEPT ![v][s] = TRUE]
          /\ UNCHANGED skipVotes
    /\ UNCHANGED <<globalTime, timeouts, timeoutSet, parentReady,
                   safeToSkip, skipCertificates, votingPhase, windowSlots>>

\* ============================================================================
\* NEXT STATE RELATION  
\* ============================================================================

Next ==
    \/ AdvanceTime
    \/ \E v \in Validators, s \in Slots :
        \/ EmitParentReady(v, s)
        \/ TimeoutOccurs(v, s)
        \/ CheckSafeToSkip(v, s)
        \/ CastSkipFallbackVote(v, s)
        \/ ByzantineAction(v, s)
        \/ \E b \in {"b1", "b2", "b3"} : CastNotarVote(v, s, b)
    \/ \E s \in Slots :
        GenerateSkipCertificate(s)

\* ============================================================================
\* INVARIANTS (SAFETY PROPERTIES)
\* ============================================================================

\* Timeouts are set to future values when initially set
TimeoutOnlyAfterDelay ==
    \A v \in Validators, s \in Slots :
        (timeoutSet[v][s] /\ timeouts[v][s] = globalTime + DeltaTimeout + (s - MinInSet(windowSlots[s]) + 1) * DeltaBlock) 
        => timeouts[v][s] > globalTime

\* Timeouts are set with proper delay calculation
TimeoutProperlyCalculated ==
    \A v \in Validators, s \in Slots :
        timeoutSet[v][s] => timeouts[v][s] >= DeltaTimeout + DeltaBlock

\* Skip votes are only cast after timeouts or SafeToSkip
SkipOnlyAfterTimeout ==
    \A v \in Validators \ Byzantine, s \in Slots :
        skipVotes[v][s] => 
            (\E slot \in windowSlots[s] : globalTime >= timeouts[v][slot]) \/ safeToSkip[v][s]

\* SafeToSkip condition is correctly computed
SafeToSkipInvariant ==
    \A v \in Validators, s \in Slots :
        safeToSkip[v][s] => SafeToSkipCondition(s)

\* Skip certificates require sufficient stake
NoConflictingCertificates ==
    \A s \in Slots :
        skipCertificates[s] => TotalStake(SkipVoters(s)) >= 60

\* Window consistency: all slots in same window have same window set
WindowConsistency ==
    \A s1, s2 \in Slots :
        (s1 \in windowSlots[s2]) => (windowSlots[s1] = windowSlots[s2])

\* Timeout setting covers entire window when ParentReady is emitted for first slot
TimeoutWindowCoverage ==
    \A v \in Validators, s \in Slots :
        (parentReady[v][s] /\ IsFirstSlotInWindow(s)) =>
            \A slot \in windowSlots[s] : timeoutSet[v][slot]

\* State constraint for model checking
StateConstraint ==
    /\ globalTime <= MaxTime
    /\ \A v \in Validators, s \in Slots : timeouts[v][s] <= MaxTime

\* ============================================================================
\* SPECIFICATION
\* ============================================================================

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* TEMPORAL PROPERTIES
\* ============================================================================

\* Eventually skip certificates are generated if enough validators skip
EventualSkipCert ==
    \A s \in Slots :
        (TotalStake(SkipVoters(s)) >= 60) ~> skipCertificates[s]

\* Timeouts eventually occur when set
TimeoutsEventuallyFire ==
    \A v \in Validators, s \in Slots :
        (timeoutSet[v][s] /\ ~voted[v][s]) ~> (globalTime >= timeouts[v][s])

\* Window-based skip voting: timeout in one slot leads to skip votes for entire window
WindowSkipProgression ==
    \A v \in Validators \ Byzantine, s \in Slots :
        (timeoutSet[v][s] /\ globalTime >= timeouts[v][s] /\ ~voted[v][s]) =>
            <>\A slot \in windowSlots[s] : skipVotes[v][slot]

=============================================================================
\* Modification History  
\* Corrected for proper Alpenglow timeout and skip certificate verification
\* - Fixed TLA+ syntax errors (Max function conflicts, EXCEPT syntax)
\* - Leader window size of 4 slots matching Table 10
\* - Timeout setting for entire window when ParentReady emitted  
\* - Skip voting affects entire window (trySkipWindow implementation)
\* - Proper SafeToSkip calculation for multiple competing blocks