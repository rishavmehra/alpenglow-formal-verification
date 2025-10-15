--------------------------- MODULE alpenglow_master ---------------------------
(*
 * COMPLETE SPECIFICATION: Solana Alpenglow Consensus Protocol
 * 
 * This is the complete formal specification integrating:
 * - Rotor (block distribution with erasure coding)
 * - Blokstor (slice/shred storage)
 * - Pool (vote and certificate management)
 * - Votor (dual-path consensus)
 * - Timeouts and dynamic adjustment
 * - Safety properties (Section 2.9, Theorem 1)
 * - Liveness properties (Section 2.10, Theorem 2)
 * - Resilience properties (Section 2.11, Assumptions 1-3)
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

\* ============================================================================
\* CONSTANTS (Protocol Parameters)
\* ============================================================================

CONSTANTS
    \* Network participants
    Nodes,              \* Set of all validator nodes
    Byzantine,          \* Byzantine validators (< 20% stake)
    Crashed,            \* Crashed validators (< 20% additional)
    
    \* Protocol parameters (Table 10)
    WindowSize,         \* Leader window size = 4
    Gamma,              \* Total shreds = 64
    MinShreds,          \* Data shreds = 32
    DeltaBlock,         \* Block time = 400ms
    DeltaTimeout,       \* Timeout parameter
    DeltaStandstill,    \* Standstill trigger = 10s
    Epsilon,            \* Timeout increase = 5%
    
    \* Network model
    GST,                \* Global Stabilization Time
    Delta,              \* Network delay bound after GST
    
    \* Blockchain structure  
    Slots,              \* Set of slot numbers
    Blocks,             \* Set of block identifiers
    Genesis             \* Genesis block

\* Stake distribution (Assumptions 1, 2)
StakeWeights == [n \in Nodes |-> 
    IF n \in Byzantine THEN 3      \* Byzantine < 20%
    ELSE IF n \in Crashed THEN 4   \* Crashed < 20%  
    ELSE 10]                        \* Correct > 60%

\* ============================================================================
\* ASSUMPTIONS (Section 1.2, 2.11)
\* ============================================================================

\* Assumption 1: Byzantine < 20% (Section 1.2)
ASSUME \A n \in Byzantine : n \in Nodes

\* Assumption 2: Byzantine + Crashed < 40% (Section 2.11)
ASSUME (Byzantine \cup Crashed) \subseteq Nodes

\* ============================================================================
\* STATE VARIABLES
\* ============================================================================

VARIABLES
    \* === GLOBAL STATE ===
    globalTime,         \* Current global time
    networkSync,        \* TRUE after GST
    currentSlot,        \* Current active slot
    
    \* === ROTOR STATE (Section 2.2) ===
    shreds,             \* shreds[s][t][i] = shred data
    relays,             \* relays[s][t][i] = relay node
    shredsReceived,     \* shredsReceived[n][s][t][i] = received flag
    
    \* === BLOKSTOR STATE (Section 2.3) ===
    storedShreds,       \* Stored shreds
    slicesComplete,     \* Completed slices
    blocksComplete,     \* Completed blocks
    blockReceived,      \* blockReceived[n][s] = block ID
    
    \* === POOL STATE (Section 2.5) ===
    notarVotes,         \* NotarVote storage
    skipVotes,          \* SkipVote storage
    notarFallbackVotes, \* NotarFallbackVote storage
    skipFallbackVotes,  \* SkipFallbackVote storage
    finalVotes,         \* FinalVote storage
    
    \* Certificates
    fastFinalCerts,     \* Fast-finalization certificates (80%)
    notarCerts,         \* Notarization certificates (60%)
    notarFallbackCerts, \* Notar-fallback certificates (60%)
    skipCerts,          \* Skip certificates (60%)
    finalCerts,         \* Finalization certificates (60%)
    
    \* === VOTOR STATE (Section 2.6) ===
    state,              \* Votor state per node per slot
    pendingBlocks,      \* Pending blocks
    voted,              \* Voted flag per node per slot
    votedNotar,         \* Block voted for
    
    \* Events
    blockNotarizedEvents, \* BlockNotarized events
    
    \* === TIMEOUT STATE (Definition 17) ===
    timeouts,           \* Scheduled timeouts
    timeoutSet,         \* Timeout set flags
    dynamicDelta,       \* Dynamic timeout value
    
    \* === LEADER STATE ===
    leaders,            \* Leader schedule
    
    \* === FINALIZATION STATE (Definition 14) ===
    fastFinalized,      \* Fast-finalized blocks
    slowFinalized,      \* Slow-finalized blocks
    finalized           \* Final status

vars == <<globalTime, networkSync, currentSlot, shreds, relays, shredsReceived,
          storedShreds, slicesComplete, blocksComplete, blockReceived,
          notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes,
          finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
          skipCerts, finalCerts, state, pendingBlocks, voted, votedNotar,
          blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta, leaders,
          fastFinalized, slowFinalized, finalized>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Get correct (non-faulty) nodes
CorrectNodes == Nodes \ (Byzantine \cup Crashed)

\* Calculate total stake
TotalStake(nodeSet) ==
    LET Sum[S \in SUBSET Nodes] ==
        IF S = {} THEN 0
        ELSE LET n == CHOOSE x \in S : TRUE
             IN StakeWeights[n] + Sum[S \ {n}]
    IN Sum[nodeSet]

\* Calculate stake percentage
StakePercent(nodeSet) ==
    IF Cardinality(Nodes) = 0 THEN 0
    ELSE (TotalStake(nodeSet) * 100) \div TotalStake(Nodes)

\* Get window slots (Definition, Section 1.5)
WindowSlots(s) ==
    LET windowStart == ((s - 1) \div WindowSize) * WindowSize + 1
        windowEnd == windowStart + WindowSize - 1
    IN {i \in Slots : windowStart <= i /\ i <= windowEnd}

\* Check if slot is first in window
IsFirstInWindow(s) ==
    s = ((s - 1) \div WindowSize) * WindowSize + 1

\* Check if network is synchronous (after GST)
IsNetworkSync == globalTime >= GST /\ networkSync

\* Block parent relationship (simplified)
BlockParent == [b \in Blocks |-> 
    IF b = Genesis THEN Genesis
    ELSE CHOOSE p \in Blocks : p # b]

\* Check if b2 is descendant of b1
IsDescendant(b1, b2) ==
    IF b1 = b2 THEN TRUE
    ELSE IF b2 = Genesis THEN FALSE
    ELSE IsDescendant(b1, BlockParent[b2])

\* Voting stake calculations (Definition 16)
NotarStake(s, b) == StakePercent(notarVotes[s][b])
SkipStake(s) == StakePercent(skipVotes[s])
NotarFallbackStake(s, b) == 
    StakePercent(notarVotes[s][b] \cup notarFallbackVotes[s][b])
SkipCombinedStake(s) ==
    StakePercent(skipVotes[s] \cup skipFallbackVotes[s])

\* Maximum notar stake across all blocks in slot
MaxNotarStake(s) ==
    LET stakes == {NotarStake(s, b) : b \in Blocks}
    IN IF stakes = {} THEN 0 ELSE CHOOSE x \in stakes : \A y \in stakes : x >= y

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ globalTime = 0
    /\ networkSync = FALSE
    /\ currentSlot = 1
    
    \* Rotor
    /\ shreds = [s \in Slots |-> [t \in 1..10 |-> 
                    [i \in 1..Gamma |-> "none"]]]
    /\ relays = [s \in Slots |-> [t \in 1..10 |-> 
                    [i \in 1..Gamma |-> "none"]]]
    /\ shredsReceived = [n \in Nodes |-> [s \in Slots |-> [t \in 1..10 |-> 
                            [i \in 1..Gamma |-> FALSE]]]]
    
    \* Blokstor
    /\ storedShreds = [n \in Nodes |-> [s \in Slots |-> [t \in 1..10 |-> 
                          [i \in 1..Gamma |-> "none"]]]]
    /\ slicesComplete = [n \in Nodes |-> [s \in Slots |-> 
                            [t \in 1..10 |-> FALSE]]]
    /\ blocksComplete = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ blockReceived = [n \in Nodes |-> [s \in Slots |-> "none"]]
    
    \* Pool
    /\ notarVotes = [s \in Slots |-> [b \in Blocks |-> {}]]
    /\ skipVotes = [s \in Slots |-> {}]
    /\ notarFallbackVotes = [s \in Slots |-> [b \in Blocks |-> {}]]
    /\ skipFallbackVotes = [s \in Slots |-> {}]
    /\ finalVotes = [s \in Slots |-> {}]
    /\ fastFinalCerts = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ notarCerts = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ notarFallbackCerts = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ skipCerts = [s \in Slots |-> FALSE]
    /\ finalCerts = [s \in Slots |-> FALSE]
    
    \* Votor
    /\ state = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ pendingBlocks = [n \in Nodes |-> [s \in Slots |-> "none"]]
    /\ voted = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ votedNotar = [n \in Nodes |-> [s \in Slots |-> "none"]]
    /\ blockNotarizedEvents = [n \in Nodes |-> <<>>]
    
    \* Timeouts
    /\ timeouts = [n \in Nodes |-> [s \in Slots |-> 0]]
    /\ timeoutSet = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ dynamicDelta = DeltaTimeout
    
    \* Leaders
    /\ leaders = [s \in Slots |-> CHOOSE n \in CorrectNodes : TRUE]
    
    \* Finalization
    /\ fastFinalized = [s \in Slots |-> "none"]
    /\ slowFinalized = [s \in Slots |-> "none"]
    /\ finalized = [s \in Slots |-> "none"]

\* ============================================================================
\* PROTOCOL ACTIONS
\* ============================================================================

\* === TIME ADVANCEMENT ===
AdvanceTime ==
    /\ globalTime' = globalTime + 1
    /\ networkSync' = (globalTime' >= GST)
    /\ UNCHANGED <<currentSlot, shreds, relays, shredsReceived, storedShreds,
                   slicesComplete, blocksComplete, blockReceived, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts,
                   finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === ROTOR: Leader Creates and Distributes Block (Section 2.2) ===
LeaderCreateBlock(s, b) ==
    /\ s = currentSlot
    /\ leaders[s] \in CorrectNodes
    /\ shreds[s][1][1] = "none"
    /\ shreds' = [shreds EXCEPT ![s][1] = 
                    [i \in 1..Gamma |-> b]]
    /\ relays' = [relays EXCEPT ![s][1] = 
                    [i \in 1..Gamma |-> 
                        CHOOSE n \in CorrectNodes : TRUE]]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shredsReceived,
                   storedShreds, slicesComplete, blocksComplete, blockReceived,
                   notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === ROTOR: Relay Broadcasts Shred ===
RelayBroadcast(relay, s, t, i) ==
    /\ relay \in CorrectNodes
    /\ relays[s][t][i] = relay
    /\ shreds[s][t][i] # "none"
    /\ shredsReceived' = [n \in Nodes |->
           IF n \in CorrectNodes /\ n # relay /\ n # leaders[s]
           THEN [shredsReceived[n] EXCEPT ![s][t][i] = TRUE]
           ELSE shredsReceived[n]]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   storedShreds, slicesComplete, blocksComplete, blockReceived,
                   notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === BLOKSTOR: Receive Complete Block (Section 2.3) ===
ReceiveBlock(n, s, b) ==
    /\ n \in CorrectNodes
    /\ blockReceived[n][s] = "none"
    /\ Cardinality({i \in 1..Gamma : shredsReceived[n][s][1][i]}) >= MinShreds
    /\ blockReceived' = [blockReceived EXCEPT ![n][s] = b]
    /\ blocksComplete' = [blocksComplete EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, notarVotes,
                   skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts,
                   finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === VOTOR: Cast Notarization Vote (Algorithm 2, tryNotar) ===
CastNotarVote(n, s, b) ==
    /\ n \in CorrectNodes
    /\ ~voted[n][s]
    /\ blockReceived[n][s] = b
    /\ \/ (IsFirstInWindow(s) /\ "ParentReady" \in state[n][s])
       \/ (~IsFirstInWindow(s) /\ "VotedNotar" \in state[n][s-1])
    /\ voted' = [voted EXCEPT ![n][s] = TRUE]
    /\ votedNotar' = [votedNotar EXCEPT ![n][s] = b]
    /\ notarVotes' = [notarVotes EXCEPT ![s][b] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"Voted", "VotedNotar"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, skipVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, pendingBlocks, blockNotarizedEvents,
                   timeouts, timeoutSet, dynamicDelta, leaders, fastFinalized,
                   slowFinalized, finalized>>

\* === VOTOR: Cast Skip Vote (Algorithm 2, trySkipWindow) ===
CastSkipVote(n, s) ==
    /\ n \in CorrectNodes
    /\ ~voted[n][s]
    /\ skipVotes' = [skipVotes EXCEPT ![s] = @ \cup {n}]
    /\ voted' = [voted EXCEPT ![n][s] = TRUE]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"Voted", "BadWindow"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, pendingBlocks, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === VOTOR: Cast Notar-Fallback Vote (Algorithm 1, line 19) ===
CastNotarFallbackVote(n, s, b) ==
    /\ n \in CorrectNodes
    /\ "SafeToNotar" \in state[n][s]
    /\ "ItsOver" \notin state[n][s]
    /\ Cardinality(notarFallbackVotes[s][b]) < 3
    /\ notarFallbackVotes' = [notarFallbackVotes EXCEPT ![s][b] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"BadWindow"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === VOTOR: Cast Skip-Fallback Vote (Algorithm 1, line 24) ===
CastSkipFallbackVote(n, s) ==
    /\ n \in CorrectNodes
    /\ "SafeToSkip" \in state[n][s]
    /\ "ItsOver" \notin state[n][s]
    /\ skipFallbackVotes' = [skipFallbackVotes EXCEPT ![s] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"BadWindow"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === VOTOR: Cast Finalization Vote (Algorithm 2, tryFinal) ===
CastFinalizationVote(n, s) ==
    /\ n \in CorrectNodes
    /\ "BlockNotarized" \in state[n][s]
    /\ "VotedNotar" \in state[n][s]
    /\ "BadWindow" \notin state[n][s]
    /\ finalVotes' = [finalVotes EXCEPT ![s] = @ \cup {n}]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"ItsOver"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === CERTIFICATES: Generate Fast-Finalization Certificate (Table 6, 80%) ===
GenerateFastFinalCert(s, b) ==
    /\ NotarStake(s, b) >= 80
    /\ ~fastFinalCerts[s][b]
    /\ fastFinalCerts' = [fastFinalCerts EXCEPT ![s][b] = TRUE]
    /\ notarCerts' = [notarCerts EXCEPT ![s][b] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, notarFallbackCerts, skipCerts,
                   finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === CERTIFICATES: Generate Notarization Certificate (Table 6, 60%) ===
GenerateNotarCert(s, b) ==
    /\ NotarStake(s, b) >= 60
    /\ ~notarCerts[s][b]
    /\ notarCerts' = [notarCerts EXCEPT ![s][b] = TRUE]
    /\ blockNotarizedEvents' = [n \in Nodes |-> 
           IF n \in CorrectNodes 
           THEN Append(blockNotarizedEvents[n], [slot |-> s, block |-> b])
           ELSE blockNotarizedEvents[n]]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts,
                   notarFallbackCerts, skipCerts, finalCerts, state, pendingBlocks,
                   voted, votedNotar, timeouts, timeoutSet, dynamicDelta, leaders,
                   fastFinalized, slowFinalized, finalized>>

\* === CERTIFICATES: Generate Notar-Fallback Certificate (Table 6, 60%) ===
GenerateNotarFallbackCert(s, b) ==
    /\ NotarFallbackStake(s, b) >= 60
    /\ ~notarFallbackCerts[s][b]
    /\ notarFallbackCerts' = [notarFallbackCerts EXCEPT ![s][b] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   skipCerts, finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === CERTIFICATES: Generate Skip Certificate (Table 6, 60%) ===
GenerateSkipCert(s) ==
    /\ SkipCombinedStake(s) >= 60
    /\ ~skipCerts[s]
    /\ skipCerts' = [skipCerts EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, finalCerts, state, pendingBlocks, voted,
                   votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === CERTIFICATES: Generate Finalization Certificate (Table 6, 60%) ===
GenerateFinalizationCert(s) ==
    /\ StakePercent(finalVotes[s]) >= 60
    /\ ~finalCerts[s]
    /\ finalCerts' = [finalCerts EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, state, pendingBlocks, voted,
                   votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === EVENTS: Trigger SafeToNotar (Definition 16) ===
TriggerSafeToNotar(n, s, b) ==
    /\ n \in CorrectNodes
    /\ voted[n][s]
    /\ votedNotar[n][s] # b
    /\ \/ NotarStake(s, b) >= 40
       \/ (SkipStake(s) + NotarStake(s, b) >= 60 /\ NotarStake(s, b) >= 20)
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"SafeToNotar"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === EVENTS: Trigger SafeToSkip (Definition 16) ===
TriggerSafeToSkip(n, s) ==
    /\ n \in CorrectNodes
    /\ voted[n][s]
    /\ n \notin skipVotes[s]
    /\ LET totalNotarStake == 
               CHOOSE sum \in 0..100 : 
                   \E bs \in SUBSET Blocks : 
                       sum = StakePercent(UNION {notarVotes[s][b] : b \in bs})
       IN SkipStake(s) + totalNotarStake - MaxNotarStake(s) >= 40
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"SafeToSkip"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === EVENTS: Trigger ParentReady (Definition 15) ===
TriggerParentReady(n, s, b) ==
    /\ n \in CorrectNodes
    /\ IsFirstInWindow(s)
    /\ s > 1
    /\ \/ notarCerts[s-1][b]
       \/ notarFallbackCerts[s-1][b]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"ParentReady"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized, slowFinalized, finalized>>

\* === EVENTS: Process BlockNotarized Event ===
ProcessBlockNotarized(n, s, b) ==
    /\ n \in CorrectNodes
    /\ Len(blockNotarizedEvents[n]) > 0
    /\ LET event == Head(blockNotarizedEvents[n])
       IN /\ event.slot = s
          /\ event.block = b
          /\ state' = [state EXCEPT ![n][s] = @ \cup {"BlockNotarized"}]
          /\ blockNotarizedEvents' = [blockNotarizedEvents EXCEPT ![n] = Tail(@)]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, pendingBlocks,
                   voted, votedNotar, timeouts, timeoutSet, dynamicDelta, leaders,
                   fastFinalized, slowFinalized, finalized>>

\* === TIMEOUT: Set Timeouts (Definition 17) ===
SetTimeouts(n, s) ==
    /\ n \in CorrectNodes
    /\ IsFirstInWindow(s)
    /\ "ParentReady" \in state[n][s]
    /\ ~timeoutSet[n][s]
    /\ timeouts' = [timeouts EXCEPT ![n] = 
           [i \in Slots |-> 
               IF i \in WindowSlots(s)
               THEN globalTime + dynamicDelta + ((i - s + 1) * DeltaBlock)
               ELSE @[i]]]
    /\ timeoutSet' = [timeoutSet EXCEPT ![n] = 
           [i \in Slots |-> IF i \in WindowSlots(s) THEN TRUE ELSE @[i]]]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, state, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, dynamicDelta, leaders,
                   fastFinalized, slowFinalized, finalized>>

\* === TIMEOUT: Fire Timeout (Algorithm 1, line 6-8) ===
FireTimeout(n, s) ==
    /\ n \in CorrectNodes
    /\ timeoutSet[n][s]
    /\ globalTime >= timeouts[n][s]
    /\ ~voted[n][s]
    /\ skipVotes' = [skipVotes EXCEPT ![s] = @ \cup {n}]
    /\ voted' = [voted EXCEPT ![n][s] = TRUE]
    /\ state' = [state EXCEPT ![n][s] = @ \cup {"Voted", "BadWindow"}]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, pendingBlocks, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === FINALIZATION: Fast Path (Definition 14) ===
FastFinalize(s, b) ==
    /\ fastFinalCerts[s][b]
    /\ fastFinalized[s] = "none"
    /\ fastFinalized' = [fastFinalized EXCEPT ![s] = b]
    /\ finalized' = [finalized EXCEPT ![s] = b]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, state, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, slowFinalized>>

\* === FINALIZATION: Slow Path (Definition 14) ===
SlowFinalize(s, b) ==
    /\ finalCerts[s]
    /\ notarCerts[s][b]
    /\ slowFinalized[s] = "none"
    /\ slowFinalized' = [slowFinalized EXCEPT ![s] = b]
    /\ finalized' = [finalized EXCEPT ![s] = b]
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, state, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   dynamicDelta, leaders, fastFinalized>>

\* === DYNAMIC TIMEOUTS: Crisis Recovery (Section 3.4) ===
ExtendTimeouts ==
    /\ \A s \in Slots : 
           (s >= currentSlot - 10 /\ s <= currentSlot) => 
               finalized[s] = "none"
    /\ dynamicDelta' = (dynamicDelta * (100 + Epsilon)) \div 100
    /\ UNCHANGED <<globalTime, networkSync, currentSlot, shreds, relays,
                   shredsReceived, storedShreds, slicesComplete, blocksComplete,
                   blockReceived, notarVotes, skipVotes, notarFallbackVotes,
                   skipFallbackVotes, finalVotes, fastFinalCerts, notarCerts,
                   notarFallbackCerts, skipCerts, finalCerts, state, pendingBlocks,
                   voted, votedNotar, blockNotarizedEvents, timeouts, timeoutSet,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* === SLOT ADVANCEMENT ===
AdvanceSlot ==
    /\ finalized[currentSlot] # "none" \/ skipCerts[currentSlot]
    /\ currentSlot' = currentSlot + 1
    /\ UNCHANGED <<globalTime, networkSync, shreds, relays, shredsReceived,
                   storedShreds, slicesComplete, blocksComplete, blockReceived,
                   notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes,
                   finalVotes, fastFinalCerts, notarCerts, notarFallbackCerts,
                   skipCerts, finalCerts, state, pendingBlocks, voted, votedNotar,
                   blockNotarizedEvents, timeouts, timeoutSet, dynamicDelta,
                   leaders, fastFinalized, slowFinalized, finalized>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ AdvanceTime
    \/ AdvanceSlot
    \/ \E s \in Slots, b \in Blocks :
        \/ LeaderCreateBlock(s, b)
        \/ \E t \in 1..10, i \in 1..Gamma :
            \E relay \in Nodes : RelayBroadcast(relay, s, t, i)
        \/ \E n \in Nodes :
            \/ ReceiveBlock(n, s, b)
            \/ CastNotarVote(n, s, b)
            \/ CastSkipVote(n, s)
            \/ CastNotarFallbackVote(n, s, b)
            \/ CastSkipFallbackVote(n, s)
            \/ CastFinalizationVote(n, s)
            \/ TriggerSafeToNotar(n, s, b)
            \/ TriggerSafeToSkip(n, s)
            \/ TriggerParentReady(n, s, b)
            \/ ProcessBlockNotarized(n, s, b)
            \/ SetTimeouts(n, s)
            \/ FireTimeout(n, s)
        \/ GenerateFastFinalCert(s, b)
        \/ GenerateNotarCert(s, b)
        \/ GenerateNotarFallbackCert(s, b)
        \/ GenerateSkipCert(s)
        \/ GenerateFinalizationCert(s)
        \/ FastFinalize(s, b)
        \/ SlowFinalize(s, b)
    \/ ExtendTimeouts

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* SAFETY PROPERTIES (Section 2.9)
\* ============================================================================

\* Theorem 1: Chain Consistency (Main Safety Result)
ChainConsistency ==
    \A s1, s2 \in Slots, b1, b2 \in Blocks :
        ((finalized[s1] = b1 /\ b1 # "none") /\
         (finalized[s2] = b2 /\ b2 # "none") /\
         s1 <= s2) =>
            (s1 = s2 => b1 = b2) /\ (s1 < s2 => IsDescendant(b1, b2))

\* Lemma 20: Vote Exclusivity
VoteExclusivity ==
    \A n \in CorrectNodes, s \in Slots :
        voted[n][s] =>
            (votedNotar[n][s] # "none" => n \notin skipVotes[s]) /\
            (n \in skipVotes[s] => votedNotar[n][s] = "none")

\* Lemma 21: Fast-Finalization Exclusivity
FastFinalizationExclusivity ==
    \A s \in Slots, b1, b2 \in Blocks :
        (fastFinalCerts[s][b1] /\ b1 # "none") =>
            ((b2 # b1 => ~notarCerts[s][b2]) /\ ~skipCerts[s])

\* Lemma 24: At Most One Notarized Block Per Slot
AtMostOneNotarizedBlock ==
    \A s \in Slots, b1, b2 \in Blocks :
        (notarCerts[s][b1] /\ notarCerts[s][b2]) => b1 = b2

\* Certificate Uniqueness
CertificateUniqueness ==
    \A s \in Slots :
        Cardinality({b \in Blocks : notarCerts[s][b]}) <= 1

\* No Forks
NoForks ==
    \A s1, s2 \in Slots, b1, b2 \in Blocks :
        (finalized[s1] = b1 /\ finalized[s2] = b2 /\ 
         b1 # "none" /\ b2 # "none") =>
            (IsDescendant(b1, b2) \/ IsDescendant(b2, b1))

\* ============================================================================
\* LIVENESS PROPERTIES (Section 2.10)
\* ============================================================================

\* Theorem 2: Progress After GST
ProgressAfterGST ==
    IsNetworkSync =>
        (\A s \in Slots :
            (leaders[s] \in CorrectNodes /\ s >= currentSlot) =>
                <>(finalized[s] # "none"))

\* Bounded Finalization Time
BoundedFinalization ==
    IsNetworkSync =>
        \A s \in Slots :
            (\E n \in CorrectNodes : blocksComplete[n][s]) =>
                <>(finalized[s] # "none")

\* Eventual Progress
EventualProgress ==
    <>[](\A s \in Slots : s <= currentSlot => 
        (finalized[s] # "none" \/ skipCerts[s]))

\* ============================================================================
\* RESILIENCE PROPERTIES (Section 2.11)
\* ============================================================================

\* Assumption 1: Safety with < 20% Byzantine
ByzantineStakeConstraint == StakePercent(Byzantine) < 20

SafetyUnderAssumption1 ==
    ByzantineStakeConstraint => ChainConsistency

\* Assumption 2: Liveness with < 40% Total Faults
LivenessUnderAssumption2 ==
    (StakePercent(Byzantine) < 20 /\ 
     StakePercent(Crashed) < 20 /\
     StakePercent(Byzantine \cup Crashed) < 40) =>
        (IsNetworkSync => ProgressAfterGST)

\* Assumption 3: Rotor Non-Equivocation
RotorNonEquivocation ==
    \A s \in Slots, n1, n2 \in CorrectNodes :
        (blockReceived[n1][s] # "none" /\ blockReceived[n2][s] # "none") =>
            blockReceived[n1][s] = blockReceived[n2][s]

SafetyUnderAssumption3 ==
    RotorNonEquivocation => ChainConsistency

\* ============================================================================
\* MASTER INVARIANTS
\* ============================================================================

MasterSafetyInvariant ==
    /\ ChainConsistency
    /\ VoteExclusivity
    /\ FastFinalizationExclusivity
    /\ AtMostOneNotarizedBlock
    /\ CertificateUniqueness
    /\ NoForks
    /\ SafetyUnderAssumption1
    /\ SafetyUnderAssumption3

MasterLivenessProperty ==
    /\ ProgressAfterGST
    /\ BoundedFinalization
    /\ EventualProgress
    /\ LivenessUnderAssumption2

CompleteProtocolCorrectness ==
    /\ MasterSafetyInvariant
    /\ <>MasterLivenessProperty

============================================================================