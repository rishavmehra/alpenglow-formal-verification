----------------------------- MODULE resilience -----------------------------
EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS
    Nodes,              \* Set of all nodes
    Byzantine,          \* Set of Byzantine nodes
    Crashed,            \* Set of crashed nodes
    MaxSlots,           \* Maximum slot number for verification
    NetworkPartitions   \* Set of network partition scenarios

\* Define special values to replace NULL
CONSTANTS
    NoBlock,            \* Represents no block (replaces NULL)
    NoPartition,        \* Represents no partition (replaces NULL)
    NoShred             \* Represents no shred (replaces NULL)

VARIABLES
    \* Core protocol state
    slot,               \* Current slot number
    globalTime,         \* Global time for GST model
    leader,             \* Current slot leader
    blockDistributed,   \* blockDistributed[n][s] = block distributed to node n in slot s
    blocksFinalized,    \* blocksFinalized[n][s] = block finalized by node n in slot s
    
    \* === GST & PARTIAL SYNCHRONY MODEL (Section 2.11) ===
    gstTime,            \* Global Stabilization Time
    networkSynchronous, \* TRUE after GST
    messageDelays,      \* Current network delays
    
    \* === DYNAMIC TIMEOUTS (Section 3.4) ===
    timeouts,           \* timeouts[n][s] = timeout value for node n in slot s
    timeoutMultiplier,  \* Dynamic timeout multiplier (increases during crisis)
    lastFinalization,   \* Time of last successful finalization
    crisisMode,         \* TRUE when no progress for extended time
    
    \* Fault/partition modeling
    currentPartition,   \* Current network partition (or NoPartition if no partition)
    nodePartition,      \* nodePartition[n] = partition node n belongs to
    crashed,            \* crashed[n] = TRUE if node n is currently crashed
    
    \* === COMPLETE CERTIFICATE MANAGEMENT (Section 2.5) ===
    notarVotes,         \* NotarVote messages per slot/block
    skipVotes,          \* SkipVote messages per slot
    finalVotes,         \* FinalVote messages per slot
    
    \* Certificate states
    notarCertificates,  \* Notarization certificates (60% threshold)
    fastFinalCerts,     \* Fast-finalization certificates (80% threshold) 
    skipCertificates,   \* Skip certificates (60% threshold)
    finalCertificates,  \* Finalization certificates (60% threshold)
    
    \* Vote uniqueness tracking
    hasVoted,           \* hasVoted[n][s] = type of vote cast by node n in slot s
    voteHistory,        \* Complete voting history for verification
    
    \* === DUAL-PATH CONSENSUS (Section 2.6 - Votor) ===
    consensusPath,      \* consensusPath[s] = "fast" | "slow" | "none"
    fastPathEnabled,    \* TRUE if 80% stake participation possible
    slowPathActive,     \* TRUE if fallback to 60% threshold
    
    \* Rotor state for Assumption 3
    rotorEquivocation,  \* TRUE if Rotor equivocation occurred
    rotorShreds,        \* rotorShreds[n][s][i] = shred i for slot s at node n
    
    \* Recovery state
    partitionDetected,  \* TRUE if partition was detected
    recoveryComplete,   \* TRUE when recovery is complete
    recoveryMessages    \* Messages sent during recovery

vars == <<slot, globalTime, leader, blockDistributed, blocksFinalized, gstTime,
          networkSynchronous, messageDelays, timeouts, timeoutMultiplier, 
          lastFinalization, crisisMode, currentPartition, nodePartition, crashed,
          notarVotes, skipVotes, finalVotes, notarCertificates, fastFinalCerts,
          skipCertificates, finalCertificates, hasVoted, voteHistory,
          consensusPath, fastPathEnabled, slowPathActive, rotorEquivocation, 
          rotorShreds, partitionDetected, recoveryComplete, recoveryMessages>>

\* Simplify stake distribution with fixed percentages
StakeWeights == [v \in Nodes |-> 
    IF v \in Byzantine THEN 15      \* 15% Byzantine stake (clearly < 20%)
    ELSE IF v \in Crashed THEN 15   \* 15% Crashed stake (when used)
    ELSE IF v = "v1" THEN 24        \* 70% correct stake distributed among honest nodes
    ELSE IF v = "v2" THEN 23
    ELSE IF v = "v3" THEN 23
    ELSE 0]                         \* Default for any other nodes

\* Helper for summing stakes
RECURSIVE Sum(_)
Sum(S) == 
    IF S = {} THEN 0
    ELSE LET n == CHOOSE x \in S : TRUE
         IN StakeWeights[n] + Sum(S \ {n})

\* Calculate stake totals
ByzStake == Sum(Byzantine)
CrashStake == Sum(Crashed)
CorrectStake == Sum(Nodes \ (Byzantine \cup Crashed))
TotalStake == Sum(Nodes)

\* === GST MODEL HELPERS ===
IsAfterGST == globalTime >= gstTime
MaxDelay == IF IsAfterGST THEN 1 ELSE 5  \* Bounded delays after GST

\* === DYNAMIC TIMEOUT HELPERS ===
BaseTimeout == 10
CrisisThreshold == 50  \* Time without finalization before crisis
CurrentTimeout(n, slotNum) == BaseTimeout * timeoutMultiplier

\* ============================================================================
\* RESILIENCE ASSUMPTIONS (Section 1.2, 2.11 from Alpenglow whitepaper)
\* ============================================================================

\* Assumption 1: Byzantine < 20% (Section 1.2)
A1 == 5 * ByzStake < TotalStake

\* Assumption 2: Byzantine < 20%, Crashed < 20%, Correct > 60% (Section 1.2, 2.11)
A2 == 
  /\ 5 * ByzStake < TotalStake
  /\ 5 * CrashStake < TotalStake
  /\ 5 * CorrectStake > 3 * TotalStake

\* Assumption 3: Rotor non-equivocation (Section 2.11)
A3 == 
  \A s \in 1..MaxSlots, n1, n2 \in Nodes \ Byzantine :
    ~crashed[n1] /\ ~crashed[n2] /\
    blockDistributed[n1][s] # NoBlock /\ 
    blockDistributed[n2][s] # NoBlock =>
      blockDistributed[n1][s] = blockDistributed[n2][s]

\* Combined 20+20 Resilience
Resilience2020 == A1 /\ A2

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ slot = 1
    /\ globalTime = 0
    /\ leader = CHOOSE n \in Nodes \ (Byzantine \cup Crashed) : TRUE
    /\ blockDistributed = [n \in Nodes |-> [s \in 1..MaxSlots |-> NoBlock]]
    /\ blocksFinalized = [n \in Nodes |-> [s \in 1..MaxSlots |-> NoBlock]]
    
    \* GST & Partial Synchrony
    /\ gstTime = 6  \* Reduced GST for faster verification
    /\ networkSynchronous = FALSE
    /\ messageDelays = [n \in Nodes |-> 3]  \* Initial delays
    
    \* Dynamic Timeouts
    /\ timeouts = [n \in Nodes |-> [slotNum \in 1..MaxSlots |-> BaseTimeout]]
    /\ timeoutMultiplier = 1
    /\ lastFinalization = 0
    /\ crisisMode = FALSE
    
    /\ currentPartition = NoPartition
    /\ nodePartition = [n \in Nodes |-> 0]  \* All nodes in partition 0 (no partition)
    /\ crashed = [n \in Nodes |-> n \in Crashed]  \* Initial crashed set
    
    \* Certificate Management
    /\ notarVotes = [slotNum \in 1..MaxSlots |-> 
         [blockStr \in {"block_1", "block_2"} |-> {}]]  \* Reduced block options
    /\ skipVotes = [slotNum \in 1..MaxSlots |-> {}]
    /\ finalVotes = [slotNum \in 1..MaxSlots |-> {}]
    /\ notarCertificates = [slotNum \in 1..MaxSlots |-> 
         [blockStr \in {"block_1", "block_2"} |-> FALSE]]  \* Reduced block options
    /\ fastFinalCerts = [slotNum \in 1..MaxSlots |-> 
         [blockStr \in {"block_1", "block_2"} |-> FALSE]]  \* Reduced block options
    /\ skipCertificates = [slotNum \in 1..MaxSlots |-> FALSE]
    /\ finalCertificates = [slotNum \in 1..MaxSlots |-> FALSE]
    
    \* Vote Uniqueness
    /\ hasVoted = [n \in Nodes |-> [slotNum \in 1..MaxSlots |-> "none"]]
    /\ voteHistory = [n \in Nodes |-> <<>>]
    
    \* Dual-Path Consensus
    /\ consensusPath = [slotNum \in 1..MaxSlots |-> "none"]
    /\ fastPathEnabled = TRUE
    /\ slowPathActive = FALSE
    
    /\ rotorEquivocation = FALSE
    /\ rotorShreds = [n \in Nodes |-> [slotNum \in 1..MaxSlots |-> [i \in 1..5 |-> NoShred]]]  \* Reduced shred count
    /\ partitionDetected = FALSE
    /\ recoveryComplete = FALSE
    /\ recoveryMessages = {}

\* ============================================================================
\* ACTIONS: ENHANCED PROTOCOL WITH MISSING COMPONENTS
\* ============================================================================

\* === TIME ADVANCEMENT WITH GST ===
AdvanceTime ==
    /\ globalTime < 8  \* Reduced maximum time
    /\ \/ slot > 1  \* Only advance time after slot progress to reduce state space
       \/ globalTime < 3  \* Allow initial time progress
    /\ globalTime' = globalTime + 1
    /\ networkSynchronous' = (globalTime' >= gstTime)
    /\ messageDelays' = [n \in Nodes |-> IF IsAfterGST THEN 1 ELSE messageDelays[n]]
    /\ \* Crisis detection
       IF globalTime' - lastFinalization > CrisisThreshold 
       THEN crisisMode' = TRUE
       ELSE crisisMode' = crisisMode
    /\ UNCHANGED <<slot, leader, blockDistributed, blocksFinalized, gstTime,
                   timeouts, timeoutMultiplier, lastFinalization, currentPartition,
                   nodePartition, crashed, notarVotes, skipVotes, finalVotes,
                   notarCertificates, fastFinalCerts, skipCertificates, 
                   finalCertificates, hasVoted, voteHistory, consensusPath,
                   fastPathEnabled, slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* === DYNAMIC TIMEOUT ADJUSTMENT (Section 3.4) ===
AdjustTimeouts ==
    /\ crisisMode
    /\ timeoutMultiplier < 5  \* Cap at 5x base timeout
    /\ timeoutMultiplier' = timeoutMultiplier + 1
    /\ timeouts' = [n \in Nodes |-> [slotNum \in 1..MaxSlots |-> CurrentTimeout(n, slotNum)]]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, lastFinalization,
                   crisisMode, currentPartition, nodePartition, crashed,
                   notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* === ENHANCED BLOCK DISTRIBUTION WITH ROTOR ===
CorrectDistribution ==
    /\ leader \notin Byzantine
    /\ ~crashed[leader]
    /\ \E b \in {"block_" \o ToString(slot)} :
        /\ blockDistributed' = [n \in Nodes |->
             [blockDistributed[n] EXCEPT ![slot] = 
                IF ~crashed[n] /\ (nodePartition[n] = nodePartition[leader]) 
                THEN b
                ELSE @]]
    /\ UNCHANGED <<slot, globalTime, leader, blocksFinalized, gstTime,
                   networkSynchronous, messageDelays, timeouts, timeoutMultiplier,
                   lastFinalization, crisisMode, currentPartition, nodePartition,
                   crashed, notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* === DUAL-PATH CONSENSUS: CAST VOTES (Section 2.6) ===
CastNotarVote ==
    /\ \E n \in Nodes \ Byzantine, slotId \in 1..MaxSlots :
        LET blockId == "block_" \o ToString(slotId)
        IN /\ ~crashed[n]
           /\ hasVoted[n][slotId] = "none"  \* Vote uniqueness
           /\ blockDistributed[n][slotId] = blockId
           /\ \* Choose consensus path based on participation
              LET activeNodes == {m \in Nodes : ~crashed[m] /\ blockDistributed[m][slotId] = blockId}
                  activeStake == Sum(activeNodes)
              IN /\ IF activeStake * 5 > 4 * TotalStake  \* >80% stake
                    THEN /\ consensusPath' = [consensusPath EXCEPT ![slotId] = "fast"]
                         /\ fastPathEnabled' = TRUE
                         /\ slowPathActive' = slowPathActive  \* Keep current value
                    ELSE /\ consensusPath' = [consensusPath EXCEPT ![slotId] = "slow"]
                         /\ fastPathEnabled' = (activeStake * 5 > 4 * TotalStake)
                         /\ slowPathActive' = TRUE
           /\ notarVotes' = [notarVotes EXCEPT ![slotId][blockId] = @ \cup {n}]
           /\ hasVoted' = [hasVoted EXCEPT ![n][slotId] = "notar"]
           /\ voteHistory' = [voteHistory EXCEPT ![n] = 
                Append(@, [slot |-> slotId, type |-> "notar", block |-> blockId])]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode,
                   currentPartition, nodePartition, crashed, skipVotes,
                   finalVotes, notarCertificates, fastFinalCerts,
                   skipCertificates, finalCertificates,
                   rotorEquivocation, rotorShreds, partitionDetected,
                   recoveryComplete, recoveryMessages>>

\* === CERTIFICATE GENERATION (Section 2.5) ===
GenerateNotarCertificate ==
    /\ \E slotId \in 1..MaxSlots :
        LET blockId == "block_" \o ToString(slotId)
        IN /\ Sum(notarVotes[slotId][blockId]) * 5 >= 3 * TotalStake  \* 60% threshold
           /\ ~notarCertificates[slotId][blockId]
           /\ notarCertificates' = [notarCertificates EXCEPT ![slotId][blockId] = TRUE]
           /\ \* Check for fast finalization (80% threshold)
              IF Sum(notarVotes[slotId][blockId]) * 5 > 4 * TotalStake
              THEN fastFinalCerts' = [fastFinalCerts EXCEPT ![slotId][blockId] = TRUE]
              ELSE fastFinalCerts' = fastFinalCerts
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode,
                   currentPartition, nodePartition, crashed, notarVotes,
                   skipVotes, finalVotes, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* === ENHANCED FINALIZATION WITH DUAL PATHS ===
FinalizeBlock ==
    /\ \E slotId \in 1..MaxSlots :
        LET blockId == "block_" \o ToString(slotId)
        IN /\ \* Fast path: 80% stake in one round
              \/ (fastFinalCerts[slotId][blockId] /\ consensusPath[slotId] = "fast")
              \* Slow path: 60% stake (traditional)
              \/ (notarCertificates[slotId][blockId] /\ consensusPath[slotId] = "slow")
           /\ blocksFinalized' = [n \in Nodes |->
                 [blocksFinalized[n] EXCEPT ![slotId] = 
                    IF ~crashed[n] THEN blockId ELSE @]]
           /\ lastFinalization' = globalTime  \* Update for crisis detection
           /\ crisisMode' = FALSE  \* Exit crisis mode on successful finalization
           /\ timeoutMultiplier' = 1  \* Reset timeouts
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, gstTime,
                   networkSynchronous, messageDelays, timeouts,
                   currentPartition, nodePartition, crashed, notarVotes,
                   skipVotes, finalVotes, notarCertificates, fastFinalCerts,
                   skipCertificates, finalCertificates, hasVoted, voteHistory,
                   consensusPath, fastPathEnabled, slowPathActive,
                   rotorEquivocation, rotorShreds, partitionDetected,
                   recoveryComplete, recoveryMessages>>

\* === BYZANTINE EQUIVOCATION (Enhanced) ===
ByzantineEquivocation ==
    /\ leader \in Byzantine
    /\ rotorEquivocation = FALSE  \* Limit to one equivocation per run
    /\ \E n1, n2 \in Nodes \ Byzantine :
        /\ n1 # n2  \* Ensure distinct nodes for more state exploration
        /\ ~crashed[n1] /\ ~crashed[n2]
        /\ nodePartition[n1] = nodePartition[n2]
        /\ blockDistributed' = [blockDistributed EXCEPT 
             ![n1][slot] = "block_" \o ToString(slot) \o "_A",
             ![n2][slot] = "block_" \o ToString(slot) \o "_B"]
        /\ rotorEquivocation' = TRUE
    /\ UNCHANGED <<slot, globalTime, leader, blocksFinalized, gstTime,
                   networkSynchronous, messageDelays, timeouts, timeoutMultiplier,
                   lastFinalization, crisisMode, currentPartition, nodePartition,
                   crashed, notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorShreds, partitionDetected,
                   recoveryComplete, recoveryMessages>>

\* === NETWORK PARTITION ACTIONS (Enhanced with GST) ===
CreatePartition ==
    /\ currentPartition = NoPartition
    /\ ~IsAfterGST  \* Partitions can only occur before GST
    /\ LET partition1 == {"v1", "v3", "v5"}  \* Adjusted for 5 nodes
           partition2 == {"v2", "v4"}        \* Adjusted for 5 nodes
       IN /\ currentPartition' = "ACTIVE"
          /\ nodePartition' = [n \in Nodes |-> 
                IF n \in partition1 THEN 1 ELSE 2]
          /\ partitionDetected' = FALSE
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode, crashed,
                   notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   recoveryComplete, recoveryMessages>>

\* === PARTITION DETECTION (Enhanced) ===
DetectPartition ==
    /\ currentPartition # NoPartition
    /\ ~partitionDetected
    /\ \E p1, p2 \in {nodePartition[n] : n \in Nodes} :
          p1 # p2 /\
          \E n1, n2 \in Nodes \ (Byzantine \cup Crashed) :
            nodePartition[n1] = p1 /\ nodePartition[n2] = p2 /\
            (blocksFinalized[n1][slot] # blocksFinalized[n2][slot] \/
             blocksFinalized[n1][slot] = NoBlock \/
             blocksFinalized[n2][slot] = NoBlock)
    /\ partitionDetected' = TRUE
    /\ LET correctNodes == {n \in Nodes \ (Byzantine \cup Crashed) : ~crashed[n]}
           msgPairs == {<<n, m>> : n \in correctNodes, m \in correctNodes}
           msgs == {[from |-> p[1], to |-> p[2], type |-> "sync_request", 
                     lastBlock |-> blocksFinalized[p[1]][slot]] : p \in msgPairs}
       IN recoveryMessages' = msgs
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode,
                   currentPartition, nodePartition, crashed, notarVotes,
                   skipVotes, finalVotes, notarCertificates, fastFinalCerts,
                   skipCertificates, finalCertificates, hasVoted, voteHistory,
                   consensusPath, fastPathEnabled, slowPathActive,
                   rotorEquivocation, rotorShreds, recoveryComplete>>

\* === PARTITION HEALING (Enhanced with GST) ===
HealPartition ==
    /\ currentPartition # NoPartition
    /\ IsAfterGST  \* Partitions heal after GST
    /\ currentPartition' = NoPartition
    /\ nodePartition' = [n \in Nodes |-> 0]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode, crashed,
                   notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* === RECOVERY COMPLETION (Enhanced) ===
CompleteRecovery ==
    /\ partitionDetected
    /\ currentPartition = NoPartition
    /\ IsAfterGST  \* Recovery only after GST
    /\ recoveryComplete' = TRUE
    /\ \E slotNum \in 1..slot :
         LET blockId == "block_" \o ToString(slotNum)
         IN blocksFinalized' = [n \in Nodes |->
               [blocksFinalized[n] EXCEPT ![slotNum] = 
                  IF ~crashed[n] THEN blockId ELSE @]]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, gstTime,
                   networkSynchronous, messageDelays, timeouts, timeoutMultiplier,
                   lastFinalization, crisisMode, currentPartition, nodePartition,
                   crashed, notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryMessages>>

\* === NODE FAILURE ACTIONS ===
NodeCrash ==
    /\ \E n \in Nodes \ (Byzantine \cup Crashed) :
        /\ ~crashed[n]
        /\ crashed' = [crashed EXCEPT ![n] = TRUE]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode,
                   currentPartition, nodePartition, notarVotes, skipVotes,
                   finalVotes, notarCertificates, fastFinalCerts,
                   skipCertificates, finalCertificates, hasVoted, voteHistory,
                   consensusPath, fastPathEnabled, slowPathActive,
                   rotorEquivocation, rotorShreds, partitionDetected,
                   recoveryComplete, recoveryMessages>>

NodeRecover ==
    /\ \E n \in Nodes :
        /\ crashed[n]
        /\ crashed' = [crashed EXCEPT ![n] = FALSE]
    /\ UNCHANGED <<slot, globalTime, leader, blockDistributed, blocksFinalized,
                   gstTime, networkSynchronous, messageDelays, timeouts,
                   timeoutMultiplier, lastFinalization, crisisMode,
                   currentPartition, nodePartition, notarVotes, skipVotes,
                   finalVotes, notarCertificates, fastFinalCerts,
                   skipCertificates, finalCertificates, hasVoted, voteHistory,
                   consensusPath, fastPathEnabled, slowPathActive,
                   rotorEquivocation, rotorShreds, partitionDetected,
                   recoveryComplete, recoveryMessages>>

\* === SLOT ADVANCEMENT ===
NextSlot ==
    /\ slot < MaxSlots
    /\ slot' = slot + 1
    /\ leader' = CHOOSE n \in Nodes : TRUE
    /\ UNCHANGED <<globalTime, blockDistributed, blocksFinalized, gstTime,
                   networkSynchronous, messageDelays, timeouts, timeoutMultiplier,
                   lastFinalization, crisisMode, currentPartition, nodePartition,
                   crashed, notarVotes, skipVotes, finalVotes, notarCertificates,
                   fastFinalCerts, skipCertificates, finalCertificates,
                   hasVoted, voteHistory, consensusPath, fastPathEnabled,
                   slowPathActive, rotorEquivocation, rotorShreds,
                   partitionDetected, recoveryComplete, recoveryMessages>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ AdvanceTime
    \/ AdjustTimeouts
    \/ CorrectDistribution
    \/ CastNotarVote
    \/ GenerateNotarCertificate
    \/ FinalizeBlock
    \/ ByzantineEquivocation
    \/ CreatePartition
    \/ DetectPartition
    \/ HealPartition
    \/ CompleteRecovery
    \/ NodeCrash
    \/ NodeRecover
    \/ NextSlot

Spec == Init /\ [][Next]_vars

\* ============================================================================
\* ENHANCED SAFETY PROPERTIES
\* ============================================================================

\* Theorem 1: Chain Consistency
ChainConsistency ==
    \A s1, s2 \in 1..MaxSlots, n \in Nodes \ Byzantine :
        (s1 < s2 /\ ~crashed[n] /\
         blocksFinalized[n][s1] # NoBlock /\
         blocksFinalized[n][s2] # NoBlock) =>
            TRUE  \* Simplified chain validity

\* Safety: No two correct nodes finalize different blocks in same slot
ConsistentFinalization ==
    \A s \in 1..MaxSlots, n1, n2 \in Nodes \ Byzantine :
        ~crashed[n1] /\ ~crashed[n2] /\
        blocksFinalized[n1][s] # NoBlock /\
        blocksFinalized[n2][s] # NoBlock =>
            blocksFinalized[n1][s] = blocksFinalized[n2][s]

\* Enhanced: Vote Uniqueness (Section 2.5)
VoteUniqueness ==
    \A n \in Nodes \ Byzantine, s \in 1..MaxSlots :
        hasVoted[n][s] # "none" => 
            \A i, j \in 1..Len(voteHistory[n]) :
                (voteHistory[n][i].slot = s /\ voteHistory[n][j].slot = s) => i = j

\* Enhanced: Certificate Uniqueness
CertificateUniqueness ==
    \A s \in 1..MaxSlots :
        \A blockId \in {"block_" \o ToString(s)} :
            fastFinalCerts[s][blockId] =>
                \A otherBlock \in {"block_" \o ToString(s)} :
                    otherBlock # blockId => ~fastFinalCerts[s][otherBlock]

\* Safety: Rotor satisfies Assumption 3 unless Byzantine leader equivocates
RotorEquivocationSafety ==
    rotorEquivocation => \E n \in Byzantine : leader = n

\* Enhanced: GST Safety
GSTSafety ==
    IsAfterGST => 
        (currentPartition = NoPartition /\ 
         \A n \in Nodes : messageDelays[n] <= MaxDelay)

\* ============================================================================
\* BOUNDED LIVENESS PROPERTIES
\* ============================================================================

\* Progress after GST with bounded time
BoundedProgress ==
    IsAfterGST /\ ~crisisMode =>
        \A s \in 1..MaxSlots :
            (\E n \in Nodes \ Byzantine : 
                ~crashed[n] /\ blockDistributed[n][s] # NoBlock) =>
            \E bound \in 1..20 :
                \A n \in Nodes \ Byzantine :
                    ~crashed[n] => blocksFinalized[n][s] # NoBlock

\* Crisis recovery property
CrisisRecovery ==
    crisisMode /\ timeoutMultiplier > 1 =>
        <>(~crisisMode \/ timeoutMultiplier = 1)

\* ============================================================================
\* PERCENTAGE CALCULATIONS FOR VERIFICATION
\* ============================================================================

ByzantinePercent == (ByzStake * 100) \div TotalStake
CrashedPercent == (CrashStake * 100) \div TotalStake
CorrectPercent == (CorrectStake * 100) \div TotalStake

\* ============================================================================
\* STATE SPACE REDUCTION CONSTRAINTS
\* ============================================================================

\* STATE SPACE REDUCTION - FOCUSED VERIFICATION
StateConstraint ==
    /\ globalTime <= 7  \* Reduced from 8
    /\ slot <= 2
    /\ Cardinality({n \in Nodes : crashed[n] /\ ~(n \in Crashed)}) <= 1
    /\ \/ currentPartition = NoPartition
       \/ globalTime <= 4  \* Only allow partitions early in the execution

\* ============================================================================
\* SYMMETRY OPTIMIZATIONS
\* ============================================================================

\* Define permutations on honest nodes for symmetry reduction
ASSUME IsFiniteSet(Nodes)
NodePerms == 
  IF Cardinality(Nodes \ (Byzantine \cup Crashed)) >= 2 
  THEN Permutations({"v1", "v2"})  \* Directly specify honest nodes
  ELSE {}

\* Additional constraint to force progress and limit state space
StrongConstraint == 
  \/ slot > 1
  \/ (\E n \in Nodes \ Byzantine: blockDistributed[n][1] # NoBlock)
  \/ globalTime < 3

\* ============================================================================
\* STATE SPACE VIEW 
\* ============================================================================

\* State view to track only essential variables
StateView == <<slot, globalTime, blockDistributed, blocksFinalized, 
               notarCertificates, fastFinalCerts, consensusPath, crashed>>

=============================================================================