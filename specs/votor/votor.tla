---------------------------- MODULE votor ----------------------------
(*
 * Complete Votor Implementation - Section 2.6, Algorithms 1 & 2
 * Exact implementation from Alpenglow whitepaper
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

\* Define NULL constant for empty/no block
NULL == "NULL"

CONSTANTS
    Nodes,              \* Set of all nodes
    Slots,              \* Set of slot numbers  
    Blocks,             \* Set of block identifiers
    Byzantine,          \* Set of Byzantine nodes
    WindowSize,         \* Leader window size (4)
    DeltaBlock,         \* Block time
    DeltaTimeout        \* Timeout parameter

\* Define stake weights directly in specification
StakeWeights == [v \in Nodes |-> 
    CASE v = "v1" -> 25
      [] v = "v2" -> 25  
      [] v = "v3" -> 20
      [] v = "v4" -> 15
      [] v = "v5" -> 15
      [] OTHER -> 0]

VARIABLES
    \* Votor State (Definition 18)
    state,              \* state[n][s] = set of state objects for node n, slot s
    pendingBlocks,      \* pendingBlocks[n][s] = pending block for node n, slot s
    
    \* Events from Blokstor and Pool
    blockEvents,        \* Block events from Blokstor
    timeoutEvents,      \* Timeout events
    blockNotarizedEvents,   \* BlockNotarized events from Pool
    parentReadyEvents,      \* ParentReady events
    safeToNotarEvents,      \* SafeToNotar events  
    safeToSkipEvents,       \* SafeToSkip events
    
    \* Votes cast
    notarVotes,         \* notarVotes[n][s][b] = set of nodes that voted notar
    skipVotes,          \* skipVotes[n][s] = set of nodes that voted skip
    notarFallbackVotes, \* notarFallbackVotes[n][s][b] = set of nodes that voted notar-fallback
    skipFallbackVotes,  \* skipFallbackVotes[n][s] = set of nodes that voted skip-fallback
    finalVotes,         \* finalVotes[n][s] = set of nodes that voted final
    
    \* Certificates
    fastFinalCerts,     \* Fast-finalization certificates
    notarCerts,         \* Notarization certificates
    notarFallbackCerts, \* Notar-fallback certificates
    skipCerts,          \* Skip certificates
    finalCerts,         \* Finalization certificates
    
    \* Time tracking
    globalTime,         \* Current time
    timeouts            \* Scheduled timeouts

vars == <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
          parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes, skipVotes,
          notarFallbackVotes, skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
          notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* ============================================================================
\* STATE OBJECTS (Definition 18)
\* ============================================================================

StateObjects == {"ParentReady", "Voted", "VotedNotar", "BlockNotarized", "ItsOver", "BadWindow"}

\* Get window slots (Algorithm 2, line 1-2)
WindowSlots(s) ==
    LET windowStart == ((s - 1) \div WindowSize) * WindowSize + 1
        windowEnd == windowStart + WindowSize - 1
    IN {i \in Slots : windowStart <= i /\ i <= windowEnd}

\* Check if slot is first in window
IsFirstSlotInWindow(s) ==
    s = CHOOSE x \in WindowSlots(s) : \A y \in WindowSlots(s) : x <= y

\* Calculate stake totals
TotalStake(nodeSet) ==
    LET SumStake[S \in SUBSET Nodes] ==
        IF S = {} THEN 0
        ELSE LET n == CHOOSE x \in S : TRUE
             IN StakeWeights[n] + SumStake[S \ {n}]
    IN SumStake[nodeSet]


SafeToNotarComplete(n, s, b) ==
    LET notar_b == TotalStake({v \in Nodes : n \in notarVotes[n][s][b]})
        skip_s == TotalStake({v \in Nodes : n \in skipVotes[n][s]})
        total == notar_b + skip_s
    IN \/ notar_b >= 40  \* Condition 1: 40% voted notar for b
       \/ (total >= 60 /\ notar_b >= 20)  \* Condition 2: 60% total with 20% for b

\* Complete SafeToSkip calculation (Definition 16)
SafeToSkipComplete(n, s) ==
    LET skip_s == TotalStake({v \in Nodes : n \in skipVotes[n][s]})
        all_notar == TotalStake(UNION {notarVotes[n][s][b] : b \in Blocks})
        max_notar == LET stakes == {TotalStake(notarVotes[n][s][b]) : b \in Blocks}
                    IN IF stakes = {} THEN 0
                       ELSE CHOOSE x \in stakes : \A y \in stakes : x >= y
    IN skip_s + all_notar - max_notar >= 40

\* Add this action to handle the complete SafeToNotar event
EmitSafeToNotarComplete(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ SafeToNotarComplete(n, s, b)
    /\ "Voted" \in state[n][s]
    /\ ~([type |-> "VotedNotar", block |-> b] \in state[n][s])
    /\ safeToNotarEvents' = [safeToNotarEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, block |-> b, condition |-> "complete"])]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToSkipEvents, notarVotes, skipVotes,
                   notarFallbackVotes, skipFallbackVotes, finalVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Add this action to handle the complete SafeToSkip event
EmitSafeToSkipComplete(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ SafeToSkipComplete(n, s)
    /\ "Voted" \in state[n][s]
    /\ ~("Skip" \in {v.type : v \in state[n][s]})
    /\ safeToSkipEvents' = [safeToSkipEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, condition |-> "complete"])]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, notarVotes, skipVotes,
                   notarFallbackVotes, skipFallbackVotes, finalVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>
\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================

TypeOK ==
    /\ state \in [Nodes -> [Slots -> SUBSET StateObjects]]
    /\ pendingBlocks \in [Nodes -> [Slots -> Blocks \cup {"NULL"}]]
    /\ notarVotes \in [Nodes -> [Slots -> [Blocks -> SUBSET Nodes]]]
    /\ skipVotes \in [Nodes -> [Slots -> SUBSET Nodes]]
    /\ notarFallbackVotes \in [Nodes -> [Slots -> [Blocks -> SUBSET Nodes]]]
    /\ skipFallbackVotes \in [Nodes -> [Slots -> SUBSET Nodes]]
    /\ finalVotes \in [Nodes -> [Slots -> SUBSET Nodes]]
    /\ globalTime \in Nat
    /\ timeouts \in [Nodes -> [Slots -> Nat \cup {0}]]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ state = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ pendingBlocks = [n \in Nodes |-> [s \in Slots |-> "NULL"]]
    /\ blockEvents = [n \in Nodes |-> <<>>]
    /\ timeoutEvents = [n \in Nodes |-> <<>>]
    /\ blockNotarizedEvents = [n \in Nodes |-> <<>>]
    /\ parentReadyEvents = [n \in Nodes |-> <<>>]
    /\ safeToNotarEvents = [n \in Nodes |-> <<>>]
    /\ safeToSkipEvents = [n \in Nodes |-> <<>>]
    /\ notarVotes = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> {}]]]
    /\ skipVotes = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ notarFallbackVotes = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> {}]]]
    /\ skipFallbackVotes = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ finalVotes = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ fastFinalCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ notarCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ notarFallbackCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ skipCerts = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ finalCerts = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ globalTime = 0
    /\ timeouts = [n \in Nodes |-> [s \in Slots |-> 0]]

\* ============================================================================
\* ALGORITHM 2: HELPER FUNCTIONS
\* ============================================================================

\* Set timeouts for window (Algorithm 2, line 3-5)
SetTimeouts(n, s) ==
    /\ IsFirstSlotInWindow(s)
    /\ \A i \in WindowSlots(s) :
        timeouts' = [timeouts EXCEPT ![n][i] = 
            globalTime + DeltaTimeout + (i - s + 1) * DeltaBlock]

\* Try to cast notarization vote (Algorithm 2, line 7-17)
TryNotar(n, s, b, parentHash) ==
    /\ "Voted" \notin state[n][s]
    /\ LET firstSlot == IsFirstSlotInWindow(s)
           parentCondition == 
               IF firstSlot 
               THEN [hash |-> parentHash] \in state[n][s]  \* ParentReady check
               ELSE "VotedNotar" \in state[n][s-1] /\ 
                    \E prevB \in Blocks : [block |-> prevB] \in state[n][s-1]
       IN parentCondition
    /\ \* Cast notarization vote
       notarVotes' = [notarVotes EXCEPT ![n][s][b] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"Voted", [type |-> "VotedNotar", block |-> b]}]
    /\ pendingBlocks' = [pendingBlocks EXCEPT ![n][s] = "NULL"]
    /\ UNCHANGED <<blockEvents, timeoutEvents, blockNotarizedEvents, parentReadyEvents,
                   safeToNotarEvents, safeToSkipEvents, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Try to cast finalization vote (Algorithm 2, line 18-21)
TryFinal(n, s, b) ==
    /\ [type |-> "BlockNotarized", block |-> b] \in state[n][s]
    /\ [type |-> "VotedNotar", block |-> b] \in state[n][s]
    /\ "BadWindow" \notin state[n][s]
    /\ finalVotes' = [finalVotes EXCEPT ![n][s] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"ItsOver"}]
    /\ UNCHANGED <<pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Try to skip window (Algorithm 2, line 22-27)
TrySkipWindow(n, s) ==
    /\ \A k \in WindowSlots(s) :
        IF "Voted" \notin state[n][k]
        THEN /\ skipVotes' = [skipVotes EXCEPT ![n][k] = @ \cup {n}]
             /\ state' = [state EXCEPT ![n][k] = @ \cup {"Voted", "BadWindow"}]
             /\ pendingBlocks' = [pendingBlocks EXCEPT ![n][k] = "NULL"]
        ELSE UNCHANGED <<skipVotes, state, pendingBlocks>>
    /\ UNCHANGED <<blockEvents, timeoutEvents, blockNotarizedEvents, parentReadyEvents,
                   safeToNotarEvents, safeToSkipEvents, notarVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Check pending blocks (Algorithm 2, line 28-30)
CheckPendingBlocks(n) ==
    \E s \in Slots :
        /\ pendingBlocks[n][s] # "NULL"
        /\ TryNotar(n, s, pendingBlocks[n][s], "parent")  \* Simplified parent

\* ============================================================================
\* ALGORITHM 1: EVENT HANDLERS
\* ============================================================================

\* Block event handler (Algorithm 1, line 1-5)
HandleBlock(n, s, hash, parentHash) ==
    IF \E b \in Blocks : TryNotar(n, s, b, parentHash)
    THEN CheckPendingBlocks(n)
    ELSE IF "Voted" \notin state[n][s]
         THEN /\ pendingBlocks' = [pendingBlocks EXCEPT ![n][s] = hash]
              /\ UNCHANGED <<state, blockEvents, timeoutEvents, blockNotarizedEvents,
                             parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                             skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                             fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                             globalTime, timeouts>>
         ELSE UNCHANGED <<pendingBlocks, state, blockEvents, timeoutEvents, blockNotarizedEvents,
                          parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                          skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                          fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                          globalTime, timeouts>>

\* Timeout event handler (Algorithm 1, line 6-8)
HandleTimeout(n, s) ==
    /\ timeouts[n][s] > 0
    /\ globalTime >= timeouts[n][s]
    /\ IF "Voted" \notin state[n][s]
       THEN TrySkipWindow(n, s)
       ELSE UNCHANGED <<state, skipVotes, pendingBlocks>>
    /\ UNCHANGED <<blockEvents, timeoutEvents, blockNotarizedEvents, parentReadyEvents,
                   safeToNotarEvents, safeToSkipEvents, notarVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* BlockNotarized event handler (Algorithm 1, line 9-11)
HandleBlockNotarized(n, s, b) ==
    /\ state' = [state EXCEPT ![n][s] = @ \cup {[type |-> "BlockNotarized", block |-> b]}]
    /\ TryFinal(n, s, b)
    /\ UNCHANGED <<pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* ParentReady event handler (Algorithm 1, line 12-15)
HandleParentReady(n, s, parentHash) ==
    /\ state' = [state EXCEPT ![n][s] = @ \cup {[type |-> "ParentReady", hash |-> parentHash]}]
    /\ CheckPendingBlocks(n)
    /\ SetTimeouts(n, s)
    /\ UNCHANGED <<blockEvents, timeoutEvents, blockNotarizedEvents, parentReadyEvents,
                   safeToNotarEvents, safeToSkipEvents, notarVotes, skipVotes,
                   notarFallbackVotes, skipFallbackVotes, finalVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, finalCerts, globalTime>>

\* SafeToNotar event handler (Algorithm 1, line 16-20)
HandleSafeToNotar(n, s, b) ==
    /\ TrySkipWindow(n, s)
    /\ IF "ItsOver" \notin state[n][s]
       THEN /\ notarFallbackVotes' = [notarFallbackVotes EXCEPT ![n][s][b] = @ \cup {n}]
            /\ state' = [state EXCEPT ![n][s] = @ \cup {"BadWindow"}]
       ELSE UNCHANGED <<notarFallbackVotes, state>>
    /\ UNCHANGED <<pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* SafeToSkip event handler (Algorithm 1, line 21-25)
HandleSafeToSkip(n, s) ==
    /\ TrySkipWindow(n, s)
    /\ IF "ItsOver" \notin state[n][s]
       THEN /\ skipFallbackVotes' = [skipFallbackVotes EXCEPT ![n][s] = @ \cup {n}]
            /\ state' = [state EXCEPT ![n][s] = @ \cup {"BadWindow"}]
       ELSE UNCHANGED <<skipFallbackVotes, state>>
    /\ UNCHANGED <<pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* ============================================================================
\* CERTIFICATE GENERATION
\* ============================================================================

\* Generate fast-finalization certificate (80% threshold)
GenerateFastFinalCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ TotalStake(notarVotes[n][s][b]) >= 80
    /\ ~fastFinalCerts[n][s][b]
    /\ fastFinalCerts' = [fastFinalCerts EXCEPT ![n][s][b] = TRUE]
    /\ notarCerts' = [notarCerts EXCEPT ![n][s][b] = TRUE]  \* Also create notar cert
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Generate notarization certificate (60% threshold)
GenerateNotarCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ TotalStake(notarVotes[n][s][b]) >= 60
    /\ ~notarCerts[n][s][b]
    /\ notarCerts' = [notarCerts EXCEPT ![n][s][b] = TRUE]
    /\ blockNotarizedEvents' = [blockNotarizedEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, block |-> b])]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, parentReadyEvents,
                   safeToNotarEvents, safeToSkipEvents, notarVotes, skipVotes,
                   notarFallbackVotes, skipFallbackVotes, finalVotes, fastFinalCerts,
                   notarFallbackCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Generate notar-fallback certificate (60% combined)
GenerateNotarFallbackCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ TotalStake(notarVotes[n][s][b] \cup notarFallbackVotes[n][s][b]) >= 60
    /\ ~notarFallbackCerts[n][s][b]
    /\ notarFallbackCerts' = [notarFallbackCerts EXCEPT ![n][s][b] = TRUE]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, skipCerts, finalCerts, globalTime, timeouts>>

\* Generate skip certificate (60% combined)
GenerateSkipCert(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ TotalStake(skipVotes[n][s] \cup skipFallbackVotes[n][s]) >= 60
    /\ ~skipCerts[n][s]
    /\ skipCerts' = [skipCerts EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, finalCerts,
                   globalTime, timeouts>>

\* Generate finalization certificate (60% threshold)
GenerateFinalCert(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ TotalStake(finalVotes[n][s]) >= 60
    /\ ~finalCerts[n][s]
    /\ finalCerts' = [finalCerts EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, fastFinalCerts,
                   notarCerts, notarFallbackCerts, skipCerts, globalTime, timeouts>>

\* ============================================================================
\* TIME AND EVENTS
\* ============================================================================

\* Advance time
AdvanceTime ==
    /\ globalTime' = globalTime + 1
    /\ UNCHANGED <<state, pendingBlocks, blockEvents, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   timeouts>>

\* Emit Block event from Blokstor
EmitBlockEvent(n, s, hash, parentHash) ==
    /\ n \in Nodes \ Byzantine
    /\ blockEvents' = [blockEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, hash |-> hash, parentHash |-> parentHash])]
    /\ UNCHANGED <<state, pendingBlocks, timeoutEvents, blockNotarizedEvents,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   globalTime, timeouts>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ AdvanceTime
    \/ \E n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
        \/ TryNotar(n, s, b, "parent")
        \/ TryFinal(n, s, b)
        \/ HandleBlockNotarized(n, s, b)
        \/ GenerateFastFinalCert(n, s, b)
        \/ GenerateNotarCert(n, s, b)
        \/ GenerateNotarFallbackCert(n, s, b)
        \/ EmitBlockEvent(n, s, b, "parent")
        \/ HandleBlock(n, s, b, "parent")
        \/ HandleSafeToNotar(n, s, b)
    \/ \E n \in Nodes \ Byzantine, s \in Slots :
        \/ TrySkipWindow(n, s)
        \/ HandleTimeout(n, s)
        \/ HandleSafeToSkip(n, s)
        \/ GenerateSkipCert(n, s)
        \/ GenerateFinalCert(n, s)
        \/ HandleParentReady(n, s, "parent")
    \/ \E n \in Nodes \ Byzantine :
        CheckPendingBlocks(n)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Lemma 20: Vote uniqueness
VoteUniqueness ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        "Voted" \in state[n][s] =>
            (Cardinality({b \in Blocks : n \in notarVotes[n][s][b]}) <= 1 /\
             (n \in skipVotes[n][s] => \A b \in Blocks : n \notin notarVotes[n][s][b]))

\* State consistency
StateConsistency ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        /\ ("ItsOver" \in state[n][s] => "Voted" \in state[n][s])
        /\ ("BadWindow" \in state[n][s] => "Voted" \in state[n][s])

\* Certificate validity
CertificateValidity ==
    \A n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
        /\ fastFinalCerts[n][s][b] => notarCerts[n][s][b]
        /\ fastFinalCerts[n][s][b] => TotalStake(notarVotes[n][s][b]) >= 80

=============================================================================