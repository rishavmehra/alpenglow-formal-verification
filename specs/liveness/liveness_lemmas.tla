--------------------------- MODULE liveness_lemmas ---------------------------
(*
 * Complete implementation of Liveness Lemmas 33-42 from Section 2.10
 * Critical for proving Theorem 2 (liveness under partial synchrony)
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS
    Nodes,              \* Set of all nodes
    Slots,              \* Set of slot numbers
    Blocks,             \* Set of block identifiers
    Byzantine,          \* Set of Byzantine nodes
    WindowSize,         \* Leader window size (4)
    Delta,              \* Network delay bound after GST
    DeltaBlock,         \* Block time
    DeltaTimeout,       \* Timeout parameter
    GST,                \* Global Stabilization Time
    StakeWeights        \* Stake weights

VARIABLES
    \* Time and synchrony
    globalTime,         \* Current global time
    networkSync,        \* TRUE if network is synchronous (after GST)
    
    \* Timeout state
    timeouts,           \* timeouts[n][s] = timeout value for node n, slot s
    timeoutSet,         \* timeoutSet[n][s] = TRUE if timeout is set
    
    \* ParentReady events
    parentReady,        \* parentReady[n][s] = TRUE if ParentReady emitted
    parentReadyTime,    \* parentReadyTime[n][s] = time when ParentReady emitted
    
    \* Voting state  
    notarVotes,         \* notarVotes[s][b] = set of nodes that voted notar
    skipVotes,          \* skipVotes[s] = set of nodes that voted skip
    voted,              \* voted[n][s] = TRUE if node n voted in slot s
    
    \* Certificate state
    notarCerts,         \* notarCerts[s][b] = TRUE if notar cert exists
    notarFallbackCerts, \* notarFallbackCerts[s][b] = TRUE if notar-fallback cert exists
    skipCerts,          \* skipCerts[s] = TRUE if skip cert exists
    
    \* Block distribution (Rotor)
    blockDistributed,   \* blockDistributed[s][b] = TRUE if block b distributed in slot s
    rotorSuccess,       \* rotorSuccess[s] = TRUE if Rotor successful for slot s
    
    \* Leader state
    leader,             \* leader[s] = leader for slot s
    blockCreated,       \* blockCreated[s][b] = TRUE if block b created for slot s
    
    \* Finalization
    finalized           \* finalized[s] = block finalized in slot s

vars == <<globalTime, networkSync, timeouts, timeoutSet, parentReady, parentReadyTime,
          notarVotes, skipVotes, voted, notarCerts, notarFallbackCerts, skipCerts,
          blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Get window slots
WindowSlots(s) ==
    LET windowStart == ((s - 1) \div WindowSize) * WindowSize + 1
        windowEnd == windowStart + WindowSize - 1
    IN {i \in Slots : windowStart <= i /\ i <= windowEnd}

\* Check if first slot in window
IsFirstSlotInWindow(s) ==
    s = CHOOSE x \in WindowSlots(s) : \A y \in WindowSlots(s) : x <= y

\* Calculate total stake
TotalStake(nodeSet) ==
    LET SumStake[S \in SUBSET Nodes] ==
        IF S = {} THEN 0
        ELSE LET n == CHOOSE x \in S : TRUE
             IN StakeWeights[n] + SumStake[S \ {n}]
    IN SumStake[nodeSet]

\* Check if network is synchronous
IsNetworkSync == globalTime >= GST /\ networkSync

\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================

TypeOK ==
    /\ globalTime \in Nat
    /\ networkSync \in BOOLEAN
    /\ timeouts \in [Nodes -> [Slots -> Nat]]
    /\ timeoutSet \in [Nodes -> [Slots -> BOOLEAN]]
    /\ parentReady \in [Nodes -> [Slots -> BOOLEAN]]
    /\ parentReadyTime \in [Nodes -> [Slots -> Nat]]
    /\ notarVotes \in [Slots -> [Blocks -> SUBSET Nodes]]
    /\ skipVotes \in [Slots -> SUBSET Nodes]
    /\ voted \in [Nodes -> [Slots -> BOOLEAN]]
    /\ notarCerts \in [Slots -> [Blocks -> BOOLEAN]]
    /\ notarFallbackCerts \in [Slots -> [Blocks -> BOOLEAN]]
    /\ skipCerts \in [Slots -> BOOLEAN]
    /\ blockDistributed \in [Slots -> [Blocks -> BOOLEAN]]
    /\ rotorSuccess \in [Slots -> BOOLEAN]
    /\ leader \in [Slots -> Nodes]
    /\ blockCreated \in [Slots -> [Blocks -> BOOLEAN]]
    /\ finalized \in [Slots -> Blocks \cup {"none"}]

\* ============================================================================
\* LEMMA 33: ParentReady leads to Timeout events
\* ============================================================================

Lemma33_ParentReadyLeadsToTimeout ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        (parentReady[n][s] /\ IsFirstSlotInWindow(s)) =>
            \A k \in WindowSlots(s) : timeoutSet[n][k]

\* Implementation: Set timeouts when ParentReady emitted
SetTimeoutsForWindow(n, s) ==
    /\ IsFirstSlotInWindow(s)
    /\ parentReady[n][s]
    /\ \A k \in WindowSlots(s) :
        /\ timeoutSet' = [timeoutSet EXCEPT ![n][k] = TRUE]
        /\ timeouts' = [timeouts EXCEPT ![n][k] = 
            parentReadyTime[n][s] + DeltaTimeout + (k - s + 1) * DeltaBlock]
    /\ UNCHANGED <<globalTime, networkSync, parentReady, parentReadyTime, notarVotes,
                   skipVotes, voted, notarCerts, notarFallbackCerts, skipCerts,
                   blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* COROLLARY 34: Timeout setting implies ParentReady
\* ============================================================================

Corollary34_TimeoutImpliesParentReady ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        timeoutSet[n][s] =>
            \E s2 \in Slots : 
                IsFirstSlotInWindow(s2) /\ s \in WindowSlots(s2) /\ parentReady[n][s2]

\* ============================================================================
\* LEMMA 35: All timeouts lead to votes
\* ============================================================================

Lemma35_TimeoutsLeadToVotes ==
    \A s \in Slots :
        (\A n \in Nodes \ Byzantine : timeoutSet[n][s]) =>
            <>(\A n \in Nodes \ Byzantine : voted[n][s])

\* Cast vote when timeout occurs
HandleTimeout(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ timeoutSet[n][s]
    /\ globalTime >= timeouts[n][s]
    /\ ~voted[n][s]
    /\ \* Cast skip vote
       skipVotes' = [skipVotes EXCEPT ![s] = @ \cup {n}]
    /\ voted' = [voted EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, timeouts, timeoutSet, parentReady,
                   parentReadyTime, notarVotes, notarCerts, notarFallbackCerts,
                   skipCerts, blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* LEMMA 36: No ItsOver without 40% stake for same block
\* ============================================================================

Lemma36_NoItsOverWithoutStake ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        LET maxNotarStake == LET stakes == {TotalStake(notarVotes[s][b]) : b \in Blocks}
                            IN IF stakes = {} THEN 0
                               ELSE CHOOSE x \in stakes : \A y \in stakes : x >= y
        IN maxNotarStake < 40 => 
            \* Node won't add ItsOver to state (simplified as won't finalize)
            finalized[s] = "none"

\* ============================================================================
\* LEMMA 37: Skip certificate or 40% notarization
\* ============================================================================

Lemma37_SkipOrNotarization ==
    \A s \in Slots :
        (\A n \in Nodes \ Byzantine : timeoutSet[n][s]) =>
            <>(skipCerts[s] \/ 
               \E b \in Blocks : TotalStake(notarVotes[s][b]) > 40)

\* Generate skip certificate when enough votes
GenerateSkipCert(s) ==
    /\ ~skipCerts[s]
    /\ TotalStake(skipVotes[s]) >= 60
    /\ skipCerts' = [skipCerts EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, timeouts, timeoutSet, parentReady,
                   parentReadyTime, notarVotes, skipVotes, voted, notarCerts,
                   notarFallbackCerts, blockDistributed, rotorSuccess, leader,
                   blockCreated, finalized>>

\* ============================================================================
\* LEMMA 38: 40% notarization leads to notar-fallback certificate
\* ============================================================================

Lemma38_NotarLeadsToFallback ==
    \A s \in Slots, b \in Blocks :
        (TotalStake(notarVotes[s][b]) > 40) =>
            <>notarFallbackCerts[s][b]

\* Generate notar-fallback certificate
GenerateNotarFallbackCert(s, b) ==
    /\ TotalStake(notarVotes[s][b]) > 40
    /\ ~notarFallbackCerts[s][b]
    /\ notarFallbackCerts' = [notarFallbackCerts EXCEPT ![s][b] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, timeouts, timeoutSet, parentReady,
                   parentReadyTime, notarVotes, skipVotes, voted, notarCerts,
                   skipCerts, blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* LEMMA 39: Window completion (skip or notar-fallback for all slots)
\* ============================================================================

Lemma39_WindowCompletion ==
    \A s \in Slots :
        (IsFirstSlotInWindow(s) /\ 
         \A n \in Nodes \ Byzantine : timeoutSet[n][s]) =>
            <>\A slot \in WindowSlots(s) :
                skipCerts[slot] \/ 
                \E b \in Blocks : notarFallbackCerts[slot][b]

\* ============================================================================
\* LEMMA 40: Window completion leads to next ParentReady
\* ============================================================================

Lemma40_WindowLeadsToNextParentReady ==
    \A s \in Slots :
        (IsFirstSlotInWindow(s) /\
         \A n \in Nodes \ Byzantine : timeoutSet[n][s]) =>
            LET nextWindow == s + WindowSize
            IN nextWindow \in Slots =>
                <>\A n \in Nodes \ Byzantine : parentReady[n][nextWindow]

\* Emit ParentReady for next window
EmitNextParentReady(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ IsFirstSlotInWindow(s)
    /\ \* All slots in previous window have certificates
       LET prevWindow == s - WindowSize
       IN prevWindow > 0 =>
           \A slot \in WindowSlots(prevWindow) :
               skipCerts[slot] \/ \E b \in Blocks : notarFallbackCerts[slot][b]
    /\ parentReady' = [parentReady EXCEPT ![n][s] = TRUE]
    /\ parentReadyTime' = [parentReadyTime EXCEPT ![n][s] = globalTime]
    /\ UNCHANGED <<globalTime, networkSync, timeouts, timeoutSet, notarVotes,
                   skipVotes, voted, notarCerts, notarFallbackCerts, skipCerts,
                   blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* LEMMA 41: All nodes set timeouts for all slots (by induction)
\* ============================================================================

Lemma41_AllNodesSetTimeouts ==
    <>\A n \in Nodes \ Byzantine, s \in Slots : timeoutSet[n][s]

\* Inductive proof structure
InductiveLemma41 ==
    LET Base == \* Initial window timeouts
            \E s \in Slots : IsFirstSlotInWindow(s) /\ s = 1 =>
                <>\A n \in Nodes \ Byzantine : parentReady[n][s]
        
        Step == \* Each window leads to next
            \A s \in Slots : 
                (IsFirstSlotInWindow(s) /\ 
                 \A n \in Nodes \ Byzantine : parentReady[n][s]) =>
                    LET next == s + WindowSize
                    IN next \in Slots => 
                        <>\A n \in Nodes \ Byzantine : parentReady[n][next]
    IN Base /\ Step

\* ============================================================================
\* LEMMA 42: Timeout propagation after GST
\* ============================================================================

Lemma42_TimeoutPropagationAfterGST ==
    \A s \in Slots :
        LET firstNode == CHOOSE n \in Nodes \ Byzantine : 
                            \A m \in Nodes \ Byzantine : 
                                parentReadyTime[n][s] <= parentReadyTime[m][s]
        IN (IsNetworkSync /\ IsFirstSlotInWindow(s) /\ 
            parentReady[firstNode][s] /\ parentReadyTime[firstNode][s] = globalTime) =>
                \A n \in Nodes \ Byzantine :
                    <>(parentReady[n][s] /\ parentReadyTime[n][s] <= globalTime + Delta)

\* Message delivery after GST
DeliverCertificateAfterGST(sender, receiver, s) ==
    /\ sender \in Nodes \ Byzantine
    /\ receiver \in Nodes \ Byzantine
    /\ IsNetworkSync
    /\ globalTime >= GST
    /\ \* Certificate exists at sender
       (skipCerts[s] \/ \E b \in Blocks : notarFallbackCerts[s][b])
    /\ \* Deliver within Delta
       globalTime <= parentReadyTime[sender][s] + Delta
    /\ parentReady' = [parentReady EXCEPT ![receiver][s] = TRUE]
    /\ parentReadyTime' = [parentReadyTime EXCEPT ![receiver][s] = globalTime]
    /\ UNCHANGED <<globalTime, networkSync, timeouts, timeoutSet, notarVotes,
                   skipVotes, voted, notarCerts, notarFallbackCerts, skipCerts,
                   blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

\* ============================================================================
\* THEOREM 2: Liveness (using Lemmas 33-42)
\* ============================================================================

Theorem2_Liveness ==
    LET correctLeader == leader \in (Nodes \ Byzantine)
        windowStart == CHOOSE s \in Slots : IsFirstSlotInWindow(s)
        rotorSuccessful == \A s \in WindowSlots(windowStart) : rotorSuccess[s]
        afterGST == globalTime >= GST
        noEarlyTimeouts == \A n \in Nodes \ Byzantine : 
                              \A s \in WindowSlots(windowStart) :
                                  ~(timeoutSet[n][s] /\ parentReadyTime[n][windowStart] < GST)
    IN (correctLeader[windowStart] /\ rotorSuccessful /\ afterGST /\ noEarlyTimeouts) =>
        <>\A s \in WindowSlots(windowStart) : finalized[s] # "none"

\* Proof structure combining lemmas
ProofTheorem2 ==
    /\ Lemma33_ParentReadyLeadsToTimeout
    /\ Corollary34_TimeoutImpliesParentReady
    /\ Lemma35_TimeoutsLeadToVotes
    /\ Lemma36_NoItsOverWithoutStake
    /\ Lemma37_SkipOrNotarization
    /\ Lemma38_NotarLeadsToFallback
    /\ Lemma39_WindowCompletion
    /\ Lemma40_WindowLeadsToNextParentReady
    /\ Lemma41_AllNodesSetTimeouts
    /\ Lemma42_TimeoutPropagationAfterGST
    => Theorem2_Liveness

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ globalTime = 0
    /\ networkSync = FALSE
    /\ timeouts = [n \in Nodes |-> [s \in Slots |-> 0]]
    /\ timeoutSet = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ parentReady = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ parentReadyTime = [n \in Nodes |-> [s \in Slots |-> 0]]
    /\ notarVotes = [s \in Slots |-> [b \in Blocks |-> {}]]
    /\ skipVotes = [s \in Slots |-> {}]
    /\ voted = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ notarCerts = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ notarFallbackCerts = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ skipCerts = [s \in Slots |-> FALSE]
    /\ blockDistributed = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ rotorSuccess = [s \in Slots |-> FALSE]
    /\ leader = [s \in Slots |-> CHOOSE n \in Nodes \ Byzantine : TRUE]
    /\ blockCreated = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ finalized = [s \in Slots |-> "none"]

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

\* Advance time and check GST
AdvanceTime ==
    /\ globalTime' = globalTime + 1
    /\ networkSync' = (globalTime' >= GST)
    /\ UNCHANGED <<timeouts, timeoutSet, parentReady, parentReadyTime, notarVotes,
                   skipVotes, voted, notarCerts, notarFallbackCerts, skipCerts,
                   blockDistributed, rotorSuccess, leader, blockCreated, finalized>>

Next ==
    \/ AdvanceTime
    \/ \E n \in Nodes, s \in Slots :
        \/ SetTimeoutsForWindow(n, s)
        \/ HandleTimeout(n, s)
        \/ EmitNextParentReady(n, s)
    \/ \E s \in Slots :
        GenerateSkipCert(s)
    \/ \E s \in Slots, b \in Blocks :
        GenerateNotarFallbackCert(s, b)
    \/ \E sender, receiver \in Nodes, s \in Slots :
        DeliverCertificateAfterGST(sender, receiver, s)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* MAIN PROPERTIES TO VERIFY
\* ============================================================================

LivenessInvariant ==
    /\ Lemma33_ParentReadyLeadsToTimeout
    /\ Corollary34_TimeoutImpliesParentReady
    /\ InductiveLemma41

LivenessProperty ==
    IsNetworkSync => Theorem2_Liveness

=============================================================================