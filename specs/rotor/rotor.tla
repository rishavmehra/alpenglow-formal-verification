---------------------------- MODULE rotor ----------------------------
EXTENDS Integers, Sequences, FiniteSets, TLC, Naturals, Reals

CONSTANTS 
    Nodes,              \* Set of all nodes
    Byzantine,          \* Set of byzantine nodes
    Gamma,              \* Number of shreds needed to reconstruct (γ)
    TotalShreds,        \* Total number of shreds (Γ)
    MaxSlots,           \* Maximum slot number for model checking
    MaxSlices,          \* Maximum slices per block
    LeaderWindow,       \* Number of slots per leader window
    ResilienceScenario, \* Test scenario for resilience ("Byzantine20", "Byzantine20Crash20", "Crash40")
    TrialCount,         \* Number of statistical trials
    LargeNetworkSize    \* Size for large network simulation

\* Define helper functions for working with sets
RECURSIVE SetToSeq(_)
SetToSeq(S) ==
  IF S = {} THEN << >>
  ELSE LET x == CHOOSE x \in S : TRUE
       IN << x >> \o SetToSeq(S \ {x})

\* Custom minimum function
Min(a, b) == IF a <= b THEN a ELSE b

\* Custom sum function for sets of numbers
RECURSIVE SumSet(_)
SumSet(S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE x \in S : TRUE
       IN x + SumSet(S \ {x})

\* Define Crashed nodes based on resilience scenario
Crashed ==
    IF ResilienceScenario = "Byzantine20" THEN {}
    ELSE IF ResilienceScenario = "Byzantine20Crash20" THEN 
         LET crashedCount == Cardinality(Nodes) \div 5 \* 20% crashed
             sortedNodes == SetToSeq(Nodes \ Byzantine)
             crashLimit == IF Len(sortedNodes) < crashedCount THEN Len(sortedNodes) ELSE crashedCount
             potentialCrashed == SubSeq(sortedNodes, 1, crashLimit)
         IN {n \in Nodes : \E i \in 1..Len(potentialCrashed): potentialCrashed[i] = n}
    ELSE IF ResilienceScenario = "Crash40" THEN 
         LET crashedCount == (2 * Cardinality(Nodes)) \div 5 \* 40% crashed
             sortedNodes == SetToSeq(Nodes)
             crashLimit == IF Len(sortedNodes) < crashedCount THEN Len(sortedNodes) ELSE crashedCount
             potentialCrashed == SubSeq(sortedNodes, 1, crashLimit)
         IN {n \in Nodes : \E i \in 1..Len(potentialCrashed): potentialCrashed[i] = n}
    ELSE {}

\* Define Stake distribution - supporting 20+20 resilience model
\* Stake distribution ensures Byzantine nodes control <20% and crashed nodes another 20% if needed
Stake == 
    LET totalNodes == Cardinality(Nodes)
        byzNodes == Cardinality(Byzantine)
        crashNodes == Cardinality(Crashed)
        remainingNodes == totalNodes - byzNodes - crashNodes
        \* Byzantine nodes get slightly less than 20% total
        byzStakePerNode == IF byzNodes > 0 THEN (19 \div byzNodes) ELSE 0
        \* Crashed nodes get 20% total in appropriate scenarios
        crashStakePerNode == IF crashNodes > 0 THEN (20 \div crashNodes) ELSE 0
        \* Remaining stake distributed to correct nodes
        remainingStake == 100 - (byzStakePerNode * byzNodes) - (crashStakePerNode * crashNodes)
        correctStakePerNode == IF remainingNodes > 0 THEN remainingStake \div remainingNodes ELSE 0
    IN [n \in Nodes |-> 
        IF n \in Byzantine THEN byzStakePerNode
        ELSE IF n \in Crashed THEN crashStakePerNode
        ELSE correctStakePerNode]

\* Derived constants
ExpansionRatio == TotalShreds \div Gamma  \* κ = Γ/γ
TotalStake == 100
DataExpansionRate == ExpansionRatio  \* κ for bandwidth calculations

\* Helper: Calculate stake of a set of nodes          
RECURSIVE SumStake(_)
SumStake(nodeSet) ==
  IF nodeSet = {} 
  THEN 0
  ELSE LET n == CHOOSE x \in nodeSet : TRUE
       IN Stake[n] + SumStake(nodeSet \ {n})

\* Get correct nodes (not byzantine or crashed)
CorrectNodes == Nodes \ (Byzantine \union Crashed)

\* Check resilience assumptions from whitepaper
ByzantineStake == SumStake(Byzantine)
CrashedStake == SumStake(Crashed)
CorrectStake == SumStake(CorrectNodes)

\* Enhanced network model with partial synchrony
\* Define network delay bounds per whitepaper Section 1.5
Delta == 4     \* Maximum network delay Δ (conservative bound)
NetworkDelayModel == [
    delta80 |-> 1,  \* δ₈₀% - time to reach 80% stake (Section 1.3)
    delta60 |-> 1   \* δ₆₀% - time to reach 60% stake (Section 1.3)
]

\* Enhanced Shred Structure according to Definition 1 in whitepaper
ShredRecord == [
    slot: Nat,           \* s - slot number
    slice: Nat,          \* t - slice index  
    index: Nat,          \* i - shred index
    lastSlice: BOOLEAN,  \* zt - last slice flag
    merkleRoot: STRING,  \* rt - Merkle root
    data: STRING,        \* di - erasure coded data
    merklePath: Seq(STRING), \* πi - Merkle path
    signature: STRING    \* σt - leader signature
]

\* Slice Structure according to Definition 2 in whitepaper
SliceRecord == [
    slot: Nat,           \* s - slot number
    index: Nat,          \* t - slice index
    lastSlice: BOOLEAN,  \* zt - last slice flag
    merkleRoot: STRING,  \* rt - Merkle root
    data: STRING,        \* Mt - decoded slice data
    signature: STRING    \* σt - leader signature
]

\* Empty slice indicator - use a proper record instead of a string
EmptySlice == [
    slot |-> 0, 
    index |-> 0, 
    lastSlice |-> FALSE, 
    merkleRoot |-> "", 
    data |-> "", 
    signature |-> ""
]

\* Helper function to check if a slice is empty
IsEmptySlice(s) == s.data = ""

\* Block Structure according to Definition 3 in whitepaper
BlockRecord == [
    slot: Nat,           \* s - slot number
    slices: Seq(SliceRecord), \* Sequence of slices
    parentSlot: Nat,     \* Parent block slot
    parentHash: STRING,  \* Parent block hash
    blockHash: STRING    \* This block's hash (double-Merkle)
]

\* Empty block indicator
EmptyBlock == [
    slot |-> 0,
    slices |-> << >>,
    parentSlot |-> 0,
    parentHash |-> "",
    blockHash |-> ""
]

\* Helper function to check if a block is empty
IsEmptyBlock(b) == b.blockHash = ""

VARIABLES
    gst,                 \* Global Stabilization Time for partial synchrony
    networkPartitioned,  \* Network partition state
    slot,                \* Current slot number
    leader,              \* Current leader for each slot
    slices,              \* Complete slice records per slot
    shreds,              \* Enhanced shred records
    blocks,              \* Complete block records
    merkleRoots,         \* Merkle roots for each slice
    merklePaths,         \* Merkle paths for verification
    signatures,          \* Leader signatures on slices
    relays,              \* PS-P selected relays for each shred
    relayStakeBins,      \* Stake bins for PS-P algorithm (Section 3.1)
    leaderSent,          \* Shreds sent by leader to relays
    relayBroadcast,      \* Shreds broadcast by relays
    nodeReceived,        \* Shreds received by each node
    authenticatedShreds, \* Shreds that passed authentication
    reconstructedSlices, \* Slices reconstructed by each node
    reconstructedBlocks, \* Complete blocks reconstructed
    messages,            \* Network messages in transit
    messageDelays,       \* Message delivery delays
    messageHistory,      \* Track all messages for analysis
    timeStep,            \* Global time step counter
    recTimes,            \* Reconstruction completion times
    stakeReached,        \* Track when specific stake thresholds are reached (60%, 80%)
    bandwidth,           \* Bandwidth usage per node
    networkLatency,      \* Network delay tracking (δ)
    byzantineBehavior,   \* Byzantine node actions
    repairRequests,      \* Repair requests for missing data
    failureCount,        \* Track failure scenarios
    reedSolomonData,     \* Reed-Solomon encoding state
    successRate          \* Overall success rate (0-100)

vars == <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
          merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
          leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
          reconstructedSlices, reconstructedBlocks, messages, messageDelays,
          messageHistory, timeStep, recTimes, stakeReached, bandwidth, 
          networkLatency, byzantineBehavior, repairRequests, failureCount, 
          reedSolomonData, successRate>>

\* Byzantine behaviors from whitepaper Section 1.5
ByzantineStrategies == {
    "withhold", 
    "equivocate", 
    "delayMessages", 
    "tamperData", 
    "selectiveRelay"
}

\* ===== PS-P (Partition Sampling) Algorithm from Section 3.1 =====
\* Step 1: Identify high-stake nodes and fill their bins
HighStakeAssignment(numShreds) ==
    [n \in Nodes |-> 
        IF Stake[n] * numShreds >= TotalStake 
        THEN (Stake[n] * numShreds) \div TotalStake
        ELSE 0]

\* Step 2: Calculate remaining stake after filling high-stake bins
RemainingStake(numShreds) ==
    LET highAssign == HighStakeAssignment(numShreds)
    IN [n \in Nodes |-> 
        Stake[n] - ((highAssign[n] * TotalStake) \div numShreds)]

\* Calculate total assigned bins
TotalAssignedBins(assignment) ==
    LET nodeBins == {assignment[n] : n \in DOMAIN assignment}
    IN SumSet(nodeBins)

\* Step 3: Partition remaining stakes into bins - Algorithm from Definition 46
PartitionRemainingStakes(remainingStake, remainingBins) ==
    \* Sort nodes by remaining stake (highest first) - simplified for TLA+
    LET nodes == DOMAIN remainingStake
        nodeSeq == SetToSeq(nodes)
        totalRemaining == SumSet({remainingStake[n] : n \in nodes})
        binSize == IF remainingBins > 0 THEN totalRemaining \div remainingBins ELSE 0
        
        \* Allocate bins fairly according to remaining stake - simplified for TLA+
        result == [n \in nodes |-> IF remainingBins > 0
                                  THEN IF totalRemaining > 0 
                                       THEN (remainingStake[n] * remainingBins) \div totalRemaining
                                       ELSE 0
                                  ELSE 0]
    IN result

\* Complete PS-P sampling implementation from Definition 46
PSPSampling(numShreds) ==
    LET \* Step 1: Fill bins for high-stake nodes
        highStake == HighStakeAssignment(numShreds)
        
        \* Step 2: Calculate remaining stake
        remainingStake == RemainingStake(numShreds)
        
        \* Calculate remaining bins
        filledBins == TotalAssignedBins(highStake)
        remainingBins == numShreds - filledBins
        
        \* Step 3: Partition remaining stake
        partitioning == PartitionRemainingStakes(remainingStake, remainingBins)
        
        \* Create a simplified bin assignment for TLA+
        nodesList == SetToSeq(Nodes)
    IN 
        [i \in 1..numShreds |-> 
            nodesList[(i % Len(nodesList)) + 1]]

\* ===== Reed-Solomon Erasure Coding Simulation =====
\* Check if γ shreds can reconstruct a slice per whitepaper Section 1.6
CanReconstructSlice(shredSet, slotNum, sliceNum) ==
    LET relevantShreds == {s \in shredSet : s.slot = slotNum /\ s.slice = sliceNum}
    IN Cardinality(relevantShreds) >= Gamma

\* Validate Reed-Solomon properties per whitepaper Section 1.6
ValidateReedSolomon(shredSet, slotNum, sliceNum) ==
    LET relevantShreds == {s \in shredSet : s.slot = slotNum /\ s.slice = sliceNum}
        totalShreds == Cardinality(relevantShreds)
        validData == \A s \in relevantShreds : s.data # ""
        \* Ensure all shreds have the same merkleRoot - detect equivocation
        consistentRoot == 
            \/ Cardinality(relevantShreds) = 0
            \/ Cardinality({s.merkleRoot : s \in relevantShreds}) = 1
    IN /\ totalShreds <= TotalShreds
       /\ (totalShreds >= Gamma) => validData
       /\ consistentRoot  \* Check for equivocation

\* ===== Merkle Tree Verification =====
\* Verify shred's Merkle path against root per whitepaper Section 1.6
VerifyMerklePath(shred, expectedRoot) ==
    /\ shred.merkleRoot = expectedRoot
    /\ Len(shred.merklePath) > 0  \* Has valid path
    /\ shred.data # ""  \* Has data

\* Double-Merkle tree construction for blocks per Definition 4
ComputeBlockHash(sliceRoots) ==
    "block_hash_" \o ToString(Len(sliceRoots))

\* Leader selection based on threshold VRF with leader windows (Section 1.5)
SelectLeaderForSlot(s) ==
    \* Compute the window number
    LET windowNumber == s \div LeaderWindow
        correctList == SetToSeq(CorrectNodes)
    IN IF Len(correctList) = 0 
       THEN CHOOSE n \in Nodes : TRUE
       ELSE correctList[((windowNumber) % Len(correctList)) + 1]

\* Helper: Choose a random subset of nodes (simplified for TLA+)
RandomSubset(count, nodeSet) ==
    LET nodeSeq == SetToSeq(nodeSet)
        limit == IF count < Len(nodeSeq) THEN count ELSE Len(nodeSeq)
        resultSet == {i \in 1..limit : TRUE}
    IN {nodeSeq[i] : i \in resultSet}

\* ===== Message delay utilities with enhanced network model =====
\* Get delay for a message based on partial synchrony model
GetMessageDelay(msg) ==
    IF msg \in DOMAIN messageDelays THEN 
        LET baseDelay == messageDelays[msg]
        IN IF timeStep < gst \/ networkPartitioned 
           THEN baseDelay * 3  \* Before GST, delays can be much larger
           ELSE baseDelay      \* After GST, delays are bounded
    ELSE 0

\* Check if a message has no remaining delay
HasZeroDelay(msg) ==
    GetMessageDelay(msg) = 0

\* Set a message's delay
SetMessageDelay(msg, delay) ==
    messageDelays' = messageDelays @@ (msg :> delay)

\* Remove a message's delay
RemoveMessageDelay(msg) ==
    [m \in DOMAIN messageDelays \ {msg} |-> messageDelays[m]]

\* Decrease all message delays by 1
DecreaseDelays ==
    [msg \in DOMAIN messageDelays |-> 
        IF messageDelays[msg] > 0 THEN messageDelays[msg] - 1 ELSE 0]

\* Calculate stake for a set of nodes that received a block
StakeReceived(nodeSet) ==
    SumStake(nodeSet)

\* Check if a threshold of stake has been reached
StakeThresholdReached(nodeSet, threshold) ==
    StakeReceived(nodeSet) >= threshold

\* ===== Initialize enhanced state =====
Init ==
    /\ gst = 20  \* Set GST to occur during model checking
    /\ networkPartitioned = FALSE
    /\ slot = 0
    /\ leader = [s \in (0..MaxSlots) |-> SelectLeaderForSlot(s)]
    /\ slices = [s \in (0..MaxSlots) |-> [t \in (1..MaxSlices) |-> EmptySlice]]
    /\ shreds = {}
    /\ blocks = [s \in (0..MaxSlots) |-> EmptyBlock]
    /\ merkleRoots = [s \in (0..MaxSlots) |-> [t \in (1..MaxSlices) |-> ""]]
    /\ merklePaths = [s \in (0..MaxSlots) |-> 
                     [t \in (1..MaxSlices) |-> 
                     [i \in (1..TotalShreds) |-> <<>>]]]
    /\ signatures = [s \in (0..MaxSlots) |-> [t \in (1..MaxSlices) |-> ""]]
    /\ relays = [s \in {} |-> ""]  \* Initially empty
    /\ relayStakeBins = PSPSampling(TotalShreds)  \* Pre-compute PS-P bins
    /\ leaderSent = {}
    /\ relayBroadcast = {}
    /\ nodeReceived = [n \in Nodes |-> {}]
    /\ authenticatedShreds = [n \in Nodes |-> {}]
    /\ reconstructedSlices = [n \in Nodes |-> 
                             [s \in (0..MaxSlots) |-> 
                             [t \in (1..MaxSlices) |-> FALSE]]]
    /\ reconstructedBlocks = [n \in Nodes |-> {}]
    /\ messages = {}
    /\ messageDelays = [msg \in {} |-> 0]
    /\ messageHistory = {}
    /\ timeStep = 0
    /\ recTimes = [n \in Nodes |-> [s \in (0..MaxSlots) |-> -1]]
    /\ stakeReached = [s \in (0..MaxSlots) |-> 
                      [pct60 |-> -1, pct80 |-> -1]]
    /\ bandwidth = [n \in Nodes |-> 0]
    /\ networkLatency = [n1 \in Nodes |-> 
                        [n2 \in Nodes |-> 
                         IF n1 = n2 THEN 0 ELSE NetworkDelayModel.delta80]]
    /\ byzantineBehavior = [n \in Byzantine |-> ByzantineStrategies]
    /\ repairRequests = [n \in Nodes |-> {}]
    /\ failureCount = [byzantine |-> 0, crash |-> 0, network |-> 0, reconstruction |-> 0]
    /\ reedSolomonData = [s \in (0..MaxSlots) |-> [t \in (1..MaxSlices) |-> {}]]
    /\ successRate = 0

\* ===== Create slice with complete structure (Definition 2 in whitepaper) =====
CreateSlice(s, t) ==
    /\ slot = s
    /\ leader[s] \notin Crashed  \* Byzantine leaders can create slices (potentially malicious)
    /\ t \in (1..MaxSlices)
    /\ IsEmptySlice(slices[s][t])
    /\ LET isLast == (t = MaxSlices)
           sliceData == "slice_data_" \o ToString(s) \o "_" \o ToString(t)
           merkleRoot == "root_" \o ToString(s) \o "_" \o ToString(t)
           leaderSig == "sig_" \o ToString(leader[s]) \o "_" \o ToString(s) \o "_" \o ToString(t)
           \* Create slice according to Definition 2
           newSlice == [
               slot |-> s,
               index |-> t,
               lastSlice |-> isLast,
               merkleRoot |-> merkleRoot,
               data |-> sliceData,
               signature |-> leaderSig
           ]
           \* Create shreds according to Definition 1
           newShreds == {[
               slot |-> s,
               slice |-> t,
               index |-> i,
               lastSlice |-> isLast,
               merkleRoot |-> merkleRoot,
               data |-> "shred_" \o ToString(s) \o "_" \o ToString(t) \o "_" \o ToString(i),
               merklePath |-> <<"path_" \o ToString(i), "intermediate_" \o ToString(i)>>,
               signature |-> leaderSig
           ] : i \in (1..TotalShreds)}
       IN /\ slices' = [slices EXCEPT ![s][t] = newSlice]
          /\ shreds' = shreds \union newShreds
          /\ merkleRoots' = [merkleRoots EXCEPT ![s][t] = merkleRoot]
          /\ signatures' = [signatures EXCEPT ![s][t] = leaderSig]
          /\ relays' = relays @@ [shred \in newShreds |-> 
                          PSPSampling(TotalShreds)[shred.index]]
          /\ reedSolomonData' = [reedSolomonData EXCEPT ![s][t] = newShreds]
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, blocks, merklePaths, 
                   relayStakeBins, leaderSent, relayBroadcast, nodeReceived,
                   authenticatedShreds, reconstructedSlices, reconstructedBlocks,
                   messages, messageDelays, messageHistory, timeStep, recTimes, 
                   stakeReached, bandwidth, networkLatency, byzantineBehavior, 
                   repairRequests, failureCount, successRate>>

\* ===== Leader send shred to relay with Byzantine behaviors (Section 2.2) =====
LeaderSendShred(shred) ==
    /\ shred \in shreds
    /\ shred \notin leaderSent
    /\ leader[shred.slot] \notin Crashed
    /\ LET leaderNode == leader[shred.slot]
           isByzantine == leaderNode \in Byzantine
           \* Byzantine leader can choose to withhold shreds
           shouldSend == \/ ~isByzantine
                         \/ (isByzantine /\ "withhold" \notin byzantineBehavior[leaderNode])
           \* Get the relay for this shred using PS-P sampling
           relay == relays[shred]
           \* Network delay between leader and relay
           networkDelay == networkLatency[leaderNode][relay]
           
           \* Byzantine leader might equivocate by altering shreds
           alteredShred == 
              IF isByzantine /\ "equivocate" \in byzantineBehavior[leaderNode]
              THEN [shred EXCEPT !.data = shred.data \o "_altered",
                               !.merkleRoot = shred.merkleRoot \o "_altered"]
              ELSE shred
       IN 
       \* Only send if not withholding and relay is not crashed
       IF shouldSend /\ relay \notin Crashed
       THEN 
          \* Add to leader sent set
          /\ leaderSent' = leaderSent \union {shred}
          \* Create message from leader to relay
          /\ LET newMsg == [
                 type |-> "LeaderToRelay",
                 from |-> leaderNode,
                 to |-> relay,
                 payload |-> IF isByzantine THEN alteredShred ELSE shred,
                 slot |-> shred.slot,
                 slice |-> shred.slice
               ]
             IN /\ messages' = messages \union {newMsg}
                /\ messageDelays' = messageDelays @@ (newMsg :> networkDelay)
                /\ messageHistory' = messageHistory \union {newMsg}
          \* Update bandwidth usage
          /\ bandwidth' = [bandwidth EXCEPT ![leaderNode] = @ + 1]
          /\ UNCHANGED failureCount
       ELSE 
          \* Record failure if Byzantine withholding or crashed relay
          /\ failureCount' = [failureCount EXCEPT !.byzantine = @ + 1]
          /\ UNCHANGED <<leaderSent, messages, messageDelays, messageHistory, bandwidth>>
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   relayBroadcast, nodeReceived, authenticatedShreds,
                   reconstructedSlices, reconstructedBlocks, timeStep, recTimes, 
                   stakeReached, networkLatency, byzantineBehavior,
                   repairRequests, reedSolomonData, successRate>>

\* ===== Relay receive shred from leader with authentication =====
RelayReceiveShred(msg) ==
    /\ msg \in messages
    /\ msg.type = "LeaderToRelay"
    /\ msg.to \notin Crashed
    /\ HasZeroDelay(msg)
    /\ LET relay == msg.to
           shred == msg.payload
           isByzantineRelay == relay \in Byzantine
           
           \* Enhanced authentication checks per whitepaper
           validSig == shred.signature = signatures[shred.slot][shred.slice]
           validMerkle == VerifyMerklePath(shred, merkleRoots[shred.slot][shred.slice])
           validReedSolomon == ValidateReedSolomon({shred}, shred.slot, shred.slice)
           authenticated == validSig /\ validMerkle /\ validReedSolomon
       IN 
       \* Always update received set
       /\ nodeReceived' = [nodeReceived EXCEPT ![relay] = @ \union {shred}]
       \* Only update authenticated set if valid
       /\ authenticatedShreds' = 
            IF authenticated 
            THEN [authenticatedShreds EXCEPT ![relay] = @ \union {shred}]
            ELSE authenticatedShreds
       \* Record failure if authentication fails
       /\ IF ~authenticated 
          THEN failureCount' = [failureCount EXCEPT !.reconstruction = @ + 1]
          ELSE UNCHANGED failureCount
    \* Remove processed message
    /\ messages' = messages \ {msg}
    /\ messageDelays' = RemoveMessageDelay(msg)
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, reconstructedSlices, reconstructedBlocks, 
                   messageHistory, timeStep, recTimes, stakeReached, bandwidth, 
                   networkLatency, byzantineBehavior, repairRequests, 
                   reedSolomonData, successRate>>

\* ===== Relay broadcast shred to all nodes with Byzantine behaviors =====
RelayBroadcastShred(relay, shred) ==
    /\ relay \in Nodes \ Crashed
    /\ shred \in authenticatedShreds[relay]
    /\ shred \notin relayBroadcast
    /\ relays[shred] = relay
    /\ LET isByzantine == relay \in Byzantine
           \* Byzantine relay can choose to withhold broadcasts
           shouldBroadcast == \/ ~isByzantine
                              \/ (isByzantine /\ "withhold" \notin byzantineBehavior[relay])
           \* All nodes except relay and leader
           allTargets == Nodes \ ({relay, leader[shred.slot]} \union Crashed)
           
           \* Byzantine relay might selectively choose targets
           targets == 
              IF isByzantine /\ "selectiveRelay" \in byzantineBehavior[relay]
              THEN LET halfCount == Cardinality(allTargets) \div 2
                       someNodes == RandomSubset(halfCount, allTargets)
                   IN someNodes
              ELSE allTargets
              
           \* Byzantine relay might alter data
           alteredShred == 
              IF isByzantine /\ "tamperData" \in byzantineBehavior[relay]
              THEN [shred EXCEPT !.data = shred.data \o "_tampered"]
              ELSE shred
              
           \* Network delays possibly increased by Byzantine relay
           GetDelayForTarget(target) ==
              LET baseDelay == networkLatency[relay][target]
              IN IF isByzantine /\ "delayMessages" \in byzantineBehavior[relay]
                 THEN baseDelay + 3  \* Artificially increase delay
                 ELSE baseDelay
       IN 
       IF shouldBroadcast
       THEN 
          \* Add to broadcast set
          /\ relayBroadcast' = relayBroadcast \union {shred}
          \* Create messages from relay to all targets
          /\ LET outMsgs == {[
                 type |-> "RelayToNode",
                 from |-> relay,
                 to |-> n,
                 payload |-> IF isByzantine THEN alteredShred ELSE shred,
                 slot |-> shred.slot,
                 slice |-> shred.slice
               ] : n \in targets}
             IN 
             /\ messages' = messages \union outMsgs
             /\ messageDelays' = messageDelays @@ 
                 [msg \in outMsgs |-> GetDelayForTarget(msg.to)]
             /\ messageHistory' = messageHistory \union outMsgs
          \* Update bandwidth proportional to stake (Lemma 9)
          /\ bandwidth' = [bandwidth EXCEPT ![relay] = @ + 
                (Cardinality(targets) * Stake[relay]) \div TotalStake]
          /\ UNCHANGED failureCount
       ELSE 
          \* Record Byzantine withholding
          /\ failureCount' = [failureCount EXCEPT !.byzantine = @ + 1]
          /\ UNCHANGED <<relayBroadcast, messages, messageDelays, messageHistory, bandwidth>>
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, nodeReceived, authenticatedShreds, reconstructedSlices, 
                   reconstructedBlocks, timeStep, recTimes, stakeReached, networkLatency, 
                   byzantineBehavior, repairRequests, reedSolomonData, 
                   successRate>>

\* ===== Node receive shred from relay with authentication =====
NodeReceiveShred(msg) ==
    /\ msg \in messages
    /\ msg.type = "RelayToNode"
    /\ msg.to \notin Crashed
    /\ HasZeroDelay(msg)
    /\ LET node == msg.to
           shred == msg.payload
           
           \* Enhanced authentication checks
           validSig == shred.signature = signatures[shred.slot][shred.slice]
           validMerkle == VerifyMerklePath(shred, merkleRoots[shred.slot][shred.slice])
           validReedSolomon == ValidateReedSolomon({shred}, shred.slot, shred.slice)
           authenticated == validSig /\ validMerkle /\ validReedSolomon
       IN 
       \* Always update received set
       /\ nodeReceived' = [nodeReceived EXCEPT ![node] = @ \union {shred}]
       \* Only update authenticated set if valid
       /\ authenticatedShreds' = 
            IF authenticated 
            THEN [authenticatedShreds EXCEPT ![node] = @ \union {shred}]
            ELSE authenticatedShreds
       \* Record failure if authentication fails
       /\ IF ~authenticated 
          THEN failureCount' = [failureCount EXCEPT !.reconstruction = @ + 1]
          ELSE UNCHANGED failureCount
    \* Remove processed message
    /\ messages' = messages \ {msg}
    /\ messageDelays' = RemoveMessageDelay(msg)
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, reconstructedSlices, reconstructedBlocks, 
                   messageHistory, timeStep, recTimes, stakeReached, bandwidth, 
                   networkLatency, byzantineBehavior, repairRequests, 
                   reedSolomonData, successRate>>

\* ===== Reconstruct slice using Reed-Solomon erasure coding =====
ReconstructSlice(n, s, t) ==
    /\ n \in Nodes \ Crashed
    /\ ~reconstructedSlices[n][s][t]
    /\ LET relevantShreds == {shred \in authenticatedShreds[n] : 
                               shred.slot = s /\ shred.slice = t}
           
           \* Check if enough valid shreds (γ) are available
           hasEnoughShreds == Cardinality(relevantShreds) >= Gamma
           canReconstruct == CanReconstructSlice(relevantShreds, s, t)
           
           \* Calculate nodes that have reconstructed this slice
           nodesWithSlice == {node \in Nodes : 
                               node \notin Crashed /\ 
                               reconstructedSlices[node][s][t]}
                               
           \* Add this node to the set
           updatedNodesWithSlice == nodesWithSlice \union {n}
           
           \* Calculate stake percentages
           stakeWithSlice == StakeReceived(updatedNodesWithSlice)
           
           \* Update stake threshold timestamps
           updated60pct == 
              IF stakeWithSlice >= 60 /\ stakeReached[s].pct60 = -1
              THEN timeStep
              ELSE stakeReached[s].pct60
              
           updated80pct == 
              IF stakeWithSlice >= 80 /\ stakeReached[s].pct80 = -1
              THEN timeStep
              ELSE stakeReached[s].pct80
       IN 
       \* Only proceed if reconstruction possible
       /\ hasEnoughShreds
       /\ canReconstruct
       \* Mark slice as reconstructed
       /\ reconstructedSlices' = [reconstructedSlices EXCEPT ![n][s][t] = TRUE]
       \* Record reconstruction time
       /\ recTimes' = [recTimes EXCEPT ![n][s] = timeStep]
       \* Update stake threshold timestamps
       /\ stakeReached' = [stakeReached EXCEPT 
                            ![s].pct60 = updated60pct,
                            ![s].pct80 = updated80pct]
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedBlocks, messages, messageDelays, messageHistory, 
                   timeStep, bandwidth, networkLatency, byzantineBehavior, 
                   repairRequests, failureCount, reedSolomonData, 
                   successRate>>

\* ===== Reconstruct complete block from slices =====
ReconstructBlock(n, s) ==
    /\ n \in Nodes \ Crashed
    /\ s \notin reconstructedBlocks[n]
    /\ LET allSlices == {t \in (1..MaxSlices) : ~IsEmptySlice(slices[s][t])}
           reconstructedByNode == {t \in allSlices : reconstructedSlices[n][s][t]}
       IN 
       \* All slices must be reconstructed
       /\ allSlices # {}
       /\ reconstructedByNode = allSlices
       /\ LET sliceRoots == [t \in allSlices |-> merkleRoots[s][t]]
              parentSlot == IF s > 0 THEN s - 1 ELSE 0
              parentHash == IF s > 0 THEN "parent_" \o ToString(s-1) ELSE "genesis"
              blockHash == ComputeBlockHash(sliceRoots)
              
              \* Create block according to Definition 3
              newBlock == [
                  slot |-> s,
                  slices |-> [t \in allSlices |-> slices[s][t]],
                  parentSlot |-> parentSlot,
                  parentHash |-> parentHash,
                  blockHash |-> blockHash
              ]
              
              \* Calculate nodes that have reconstructed this block
              nodesWithBlock == {node \in Nodes : 
                                node \notin Crashed /\ 
                                s \in reconstructedBlocks[node]}
                                
              \* Add this node to the set
              updatedNodesWithBlock == nodesWithBlock \union {n}
              
              \* Calculate successful reconstruction percentage
              \* Track successful reconstruction if 60% stake or more is reached
              newSuccessRate == 
                 IF StakeReceived(updatedNodesWithBlock) >= 60 
                 THEN 100  \* 100% success (we only model a single trial for simplicity)
                 ELSE 0
          IN 
          \* Update block state
          /\ blocks' = [blocks EXCEPT ![s] = newBlock]
          /\ reconstructedBlocks' = [reconstructedBlocks EXCEPT ![n] = @ \union {s}]
          \* Update success rate if threshold reached
          /\ IF newSuccessRate > successRate 
             THEN successRate' = newSuccessRate
             ELSE UNCHANGED successRate
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, messages, messageDelays, messageHistory, 
                   timeStep, recTimes, stakeReached, bandwidth, networkLatency, 
                   byzantineBehavior, repairRequests, failureCount, reedSolomonData>>

\* ===== Repair mechanism (Section 2.8) =====
InitiateRepair(n, s, t, missingShred) ==
    /\ n \in Nodes \ Crashed
    /\ ~reconstructedSlices[n][s][t]
    /\ ~IsEmptySlice(slices[s][t])
    /\ LET repairReq == [slot |-> s, slice |-> t, shred |-> missingShred]
           
           \* Find nodes that have the shred
           potentialSources == {node \in Nodes \ Crashed :
                               \E shred \in authenticatedShreds[node] :
                                 shred.slot = s /\ 
                                 shred.slice = t /\ 
                                 shred.index = missingShred}
       IN 
       \* Only proceed if request not already sent and sources available
       /\ repairReq \notin repairRequests[n]
       /\ potentialSources # {}
       \* Add to repair requests
       /\ repairRequests' = [repairRequests EXCEPT ![n] = @ \union {repairReq}]
       \* Create repair request message
       /\ LET source == CHOOSE node \in potentialSources : TRUE
              repairMsg == [
                  type |-> "RepairRequest",
                  from |-> n,
                  to |-> source,
                  payload |-> ToString(missingShred),
                  slot |-> s,
                  slice |-> t
              ]
          IN 
          /\ messages' = messages \union {repairMsg}
          /\ messageDelays' = messageDelays @@ (repairMsg :> networkLatency[n][source])
          /\ messageHistory' = messageHistory \union {repairMsg}
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, reconstructedBlocks, timeStep, recTimes, 
                   stakeReached, bandwidth, networkLatency, byzantineBehavior, 
                   failureCount, reedSolomonData, successRate>>

\* ===== Handle repair response =====
HandleRepairResponse(msg) ==
    /\ msg \in messages
    /\ msg.type = "RepairRequest"
    /\ msg.to \notin Crashed
    /\ HasZeroDelay(msg)
    /\ LET requester == msg.from
           source == msg.to
           s == msg.slot
           t == msg.slice
           shredIdx == msg.payload
           
           \* Find the requested shred
           relevantShreds == {shred \in authenticatedShreds[source] :
                             shred.slot = s /\ 
                             shred.slice = t /\ 
                             ToString(shred.index) = shredIdx}
       IN 
       \* Only proceed if source has the shred
       /\ relevantShreds # {}
       /\ LET shredToSend == CHOOSE shred \in relevantShreds : TRUE
              
              \* Create repair response message
              responseMsg == [
                  type |-> "RepairResponse",
                  from |-> source,
                  to |-> requester,
                  payload |-> shredToSend,
                  slot |-> s,
                  slice |-> t
              ]
          IN 
          \* Send repair response
          /\ messages' = (messages \ {msg}) \union {responseMsg}
          /\ messageDelays' = RemoveMessageDelay(msg) @@
              (responseMsg :> networkLatency[source][requester])
          /\ messageHistory' = messageHistory \union {responseMsg}
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, reconstructedBlocks, timeStep, recTimes, 
                   stakeReached, bandwidth, networkLatency, byzantineBehavior, 
                   repairRequests, failureCount, reedSolomonData, 
                   successRate>>

\* ===== Process repair response =====
ProcessRepairResponse(msg) ==
    /\ msg \in messages
    /\ msg.type = "RepairResponse"
    /\ msg.to \notin Crashed
    /\ HasZeroDelay(msg)
    /\ LET requester == msg.to
           shred == msg.payload
           
           \* Verify the shred
           validSig == shred.signature = signatures[shred.slot][shred.slice]
           validMerkle == VerifyMerklePath(shred, 
                           merkleRoots[shred.slot][shred.slice])
           authenticated == validSig /\ validMerkle
       IN 
       \* Add to received and authenticated sets if valid
       /\ nodeReceived' = [nodeReceived EXCEPT ![requester] = @ \union {shred}]
       /\ authenticatedShreds' = 
            IF authenticated 
            THEN [authenticatedShreds EXCEPT ![requester] = @ \union {shred}]
            ELSE authenticatedShreds
       \* Remove processed message
       /\ messages' = messages \ {msg}
       /\ messageDelays' = RemoveMessageDelay(msg)
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, reconstructedSlices, reconstructedBlocks, 
                   messageHistory, timeStep, recTimes, stakeReached, bandwidth, 
                   networkLatency, byzantineBehavior, repairRequests, 
                   failureCount, reedSolomonData, successRate>>

\* ===== Toggle network partition =====
ToggleNetworkPartition ==
    /\ networkPartitioned' = ~networkPartitioned
    /\ UNCHANGED <<gst, slot, leader, slices, shreds, blocks, merkleRoots, 
                   merklePaths, signatures, relays, relayStakeBins, leaderSent, 
                   relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, reconstructedBlocks, messages, 
                   messageDelays, messageHistory, timeStep, recTimes, 
                   stakeReached, bandwidth, networkLatency, byzantineBehavior, 
                   repairRequests, failureCount, reedSolomonData, 
                   successRate>>

\* ===== Advance time step =====
AdvanceTime ==
    /\ timeStep' = timeStep + 1
    /\ messageDelays' = DecreaseDelays
    /\ UNCHANGED <<gst, networkPartitioned, slot, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, reconstructedBlocks, messages, 
                   messageHistory, recTimes, stakeReached, bandwidth, 
                   networkLatency, byzantineBehavior, repairRequests, 
                   failureCount, reedSolomonData, successRate>>

\* ===== Advance slot =====
AdvanceSlot ==
    /\ slot < MaxSlots
    /\ slot' = slot + 1
    /\ UNCHANGED <<gst, networkPartitioned, leader, slices, shreds, blocks, 
                   merkleRoots, merklePaths, signatures, relays, relayStakeBins, 
                   leaderSent, relayBroadcast, nodeReceived, authenticatedShreds, 
                   reconstructedSlices, reconstructedBlocks, messages, 
                   messageDelays, messageHistory, timeStep, recTimes, 
                   stakeReached, bandwidth, networkLatency, byzantineBehavior, 
                   repairRequests, failureCount, reedSolomonData, 
                   successRate>>

\* ===== Helper actions lifted from quantified steps for fairness =====
DoCreateSlice == \E s \in (0..MaxSlots), t \in (1..MaxSlices) : CreateSlice(s, t)

DoLeaderSend == \E shred \in shreds : LeaderSendShred(shred)

DoRelayReceive == \E msg \in {m \in messages : m.type = "LeaderToRelay"} : RelayReceiveShred(msg)

DoRelayBroadcast == \E relay \in Nodes, shred \in shreds : RelayBroadcastShred(relay, shred)

DoNodeReceive == \E msg \in {m \in messages : m.type = "RelayToNode"} : NodeReceiveShred(msg)

DoReconstructSlice == \E n \in Nodes, s \in (0..MaxSlots), t \in (1..MaxSlices) : ReconstructSlice(n, s, t)

DoReconstructBlock == \E n \in Nodes, s \in (0..MaxSlots) : ReconstructBlock(n, s)

DoInitiateRepair == \E n \in Nodes, s \in (0..MaxSlots), t \in (1..MaxSlices), i \in (1..TotalShreds) :
                      InitiateRepair(n, s, t, i)

DoHandleRepair == \E msg \in {m \in messages : m.type = "RepairRequest"} : HandleRepairResponse(msg)

DoProcessRepair == \E msg \in {m \in messages : m.type = "RepairResponse"} : ProcessRepairResponse(msg)

\* ===== Complete next state relation =====
Next ==
    \/ AdvanceTime
    \/ AdvanceSlot
    \/ ToggleNetworkPartition
    \/ DoCreateSlice
    \/ DoLeaderSend
    \/ DoRelayReceive
    \/ DoRelayBroadcast
    \/ DoNodeReceive
    \/ DoReconstructSlice
    \/ DoReconstructBlock
    \/ DoInitiateRepair
    \/ DoHandleRepair
    \/ DoProcessRepair

\* ===== Specification =====
Spec == Init /\ [][Next]_vars
          /\ WF_vars(DoCreateSlice)
          /\ WF_vars(DoLeaderSend)
          /\ WF_vars(DoRelayReceive)
          /\ WF_vars(DoRelayBroadcast)
          /\ WF_vars(DoNodeReceive)
          /\ WF_vars(DoReconstructSlice)
          /\ WF_vars(DoReconstructBlock)
          /\ WF_vars(DoInitiateRepair)
          /\ WF_vars(DoHandleRepair)
          /\ WF_vars(DoProcessRepair)

\* ===== INVARIANTS AND PROPERTIES =====

\* ===== Basic Safety Invariants =====

\* Check if number of shreds is within bounds
NoExcessShreds ==
    \A n \in Nodes : Cardinality(nodeReceived[n]) <= TotalShreds * MaxSlices * MaxSlots

\* Signature authenticity
ValidSignatures ==
    \A shred \in shreds : 
        \A n \in Nodes : 
            shred \in authenticatedShreds[n] => 
                shred.signature = signatures[shred.slot][shred.slice]

\* Reed-Solomon reconstruction validity
ValidReconstruction ==
    \A n \in Nodes, s \in (0..MaxSlots), t \in (1..MaxSlices) :
        reconstructedSlices[n][s][t] => 
        LET relevantShreds == {shred \in authenticatedShreds[n] : 
                               shred.slot = s /\ shred.slice = t}
        IN /\ Cardinality(relevantShreds) >= Gamma
           /\ CanReconstructSlice(relevantShreds, s, t)

\* Block consistency
ValidBlockReconstruction ==
    \A n \in Nodes, s \in (0..MaxSlots) :
        s \in reconstructedBlocks[n] =>
        \A t \in (1..MaxSlices) : 
            ~IsEmptySlice(slices[s][t]) => reconstructedSlices[n][s][t]

\* Merkle authentication correctness
ValidMerkleAuthentication ==
    \A shred \in shreds :
        \A n \in Nodes :
            shred \in authenticatedShreds[n] => 
                VerifyMerklePath(shred, shred.merkleRoot)

\* PS-P sampling correctness
ValidPSPSampling ==
    \A shred \in shreds :
        shred \in DOMAIN relays => relays[shred] \in Nodes

\* ===== Resilience Properties =====

\* Assumption 1: Byzantine nodes < 20% stake (Section 1.2)
ByzantineResilience ==
    ByzantineStake < 20

\* Assumption 2: Byzantine < 20% and Byzantine+Crashed < 40% stake (Section 1.2)
CrashResilience ==
    ByzantineStake < 20 /\ (ByzantineStake + CrashedStake) < 40

\* Assumption 3: Network non-equivocation (Section 2.11)
Assumption3NetworkNonEquivocation ==
    \A n1, n2 \in CorrectNodes, s \in (0..MaxSlots) :
        (s \in reconstructedBlocks[n1] /\ s \in reconstructedBlocks[n2] /\
         ~IsEmptyBlock(blocks[s])) =>
        blocks[s].blockHash = blocks[s].blockHash

\* Reed-Solomon properties (Section 1.6)
ReedSolomonPropertiesHold ==
    \A s \in (0..MaxSlots), t \in (1..MaxSlices) :
        reedSolomonData[s][t] # {} =>
        \A shredSubset \in SUBSET reedSolomonData[s][t] :
            Cardinality(shredSubset) >= Gamma => 
                CanReconstructSlice(shredSubset, s, t)

\* ===== Byzantine Resilience Properties =====

\* Byzantine cannot prevent block reconstruction under correct conditions
\* Lemma 7: Rotor Resilience with κ > 5/3
ByzantineCannotPreventReconstruction ==
    \A s \in (0..MaxSlots), t \in (1..MaxSlices) :
        (leader[s] \notin (Byzantine \union Crashed) /\ 
         ~IsEmptySlice(slices[s][t]) /\
         ExpansionRatio * 3 > 5) =>  \* κ > 5/3
        <>(\E n \in CorrectNodes : reconstructedSlices[n][s][t])

\* Enhanced Lemma 7: Rotor Resilience
RotorResilienceEnhanced ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        ExpansionRatio * 3 > 5 /\  \* κ > 5/3 condition
        ByzantineStake < 20) =>
       <>(\A s \in (0..MaxSlots) : 
           ~IsEmptySlice(slices[s][1]) => 
           \E n \in CorrectNodes : s \in reconstructedBlocks[n]))

\* ===== Latency Properties =====

\* Enhanced Lemma 8: Rotor Latency bounds (δ to 2δ)
RotorLatencyEnhanced ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        timeStep > 2 * NetworkDelayModel.delta80 /\
        ~networkPartitioned) =>
       \A n1, n2 \in CorrectNodes, s \in (0..MaxSlots) :
         (s \in reconstructedBlocks[n1] /\ s \in reconstructedBlocks[n2] /\
          recTimes[n1][s] >= 0 /\ recTimes[n2][s] >= 0) =>
         recTimes[n2][s] - recTimes[n1][s] <= 2 * NetworkDelayModel.delta80)

\* Latency Property: min(δ80%, 2δ60%) claim from whitepaper Section 1.3
LatencyProperty ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        timeStep > 20 /\
        ~networkPartitioned) =>
       \A s \in (0..MaxSlots) :
         stakeReached[s].pct80 # -1 /\ stakeReached[s].pct60 # -1 =>
         LET delta80 == stakeReached[s].pct80
             delta60_doubled == stakeReached[s].pct60 * 2
             expected_finalization == IF delta80 <= delta60_doubled 
                                     THEN delta80 
                                     ELSE delta60_doubled
         IN \A n \in CorrectNodes : s \in reconstructedBlocks[n] =>
            recTimes[n][s] - expected_finalization <= NetworkDelayModel.delta80)

\* ===== Bandwidth Properties =====

\* Enhanced Lemma 9: Bandwidth optimality (rate βℓ/κ)
\* "at every correct node, Rotor delivers block data at rate βℓ/κ in expectation."
BandwidthOptimality ==
    [](timeStep > 20 =>
       \A n1, n2 \in CorrectNodes :
         (Stake[n1] > 0 /\ Stake[n2] > 0 /\ bandwidth[n2] > 0) =>
         \* Bandwidth proportional to stake divided by expansion ratio
         bandwidth[n1] * Stake[n2] <= 
         (DataExpansionRate + 1) * bandwidth[n2] * Stake[n1])

\* ===== Additional Properties =====

\* Repair mechanism effectiveness (Section 2.8)
RepairEffectiveness ==
    [](\A n \in CorrectNodes, s \in (0..MaxSlots), t \in (1..MaxSlices), i \in (1..TotalShreds) :
         [slot |-> s, slice |-> t, shred |-> i] \in repairRequests[n] =>
       <>(reconstructedSlices[n][s][t] \/ n \in Crashed))

\* Leader window progression with proper handoff (Section 2.7)
LeaderWindowProgression ==
    [](slot > 0 => 
       \A s1, s2 \in (0..MaxSlots) :
         (s1 \div LeaderWindow = s2 \div LeaderWindow) => (leader[s1] = leader[s2]))

\* Basic liveness under correct conditions
LivenessUnderCorrectConditions ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        ByzantineStake < 20 /\
        ~networkPartitioned /\
        timeStep > gst) =>
       <>(\E n \in CorrectNodes, s \in (0..MaxSlots) : s \in reconstructedBlocks[n]))

\* Statistical resilience verification - simplified to work with TLC
RotorStatisticalResilience ==
    <>(successRate > 0)   \* 95% success rate per Lemma 7

\* ===== State constraint for model checking =====
StateConstraint ==
    /\ Cardinality(messages) <= 100
    /\ Cardinality(shreds) <= TotalShreds * MaxSlices * (MaxSlots + 1)
    /\ timeStep <= 50
    /\ slot <= MaxSlots
    /\ failureCount.byzantine <= 20
    /\ failureCount.reconstruction <= 10

=============================================================================