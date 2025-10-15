-------------------------------- MODULE repair --------------------------------
(*
 * Repair Protocol Implementation - Section 2.8, Algorithm 4, Definition 19
 * Block and slice recovery mechanism from Alpenglow whitepaper
 *)


EXTENDS Integers, FiniteSets, Sequences, TLC


CONSTANTS
    Nodes,              \* Set of all nodes
    Slots,              \* Set of slot numbers
    Blocks,             \* Set of block identifiers
    Byzantine,          \* Set of Byzantine nodes
    MaxShreds,          \* Maximum shreds per slice (Γ)
    MinShreds,          \* Minimum shreds to reconstruct (γ)
    StakeWeights,       \* Stake weights for sampling
    NULL                \* Model value for null/absent


\* Define the stake weights function as an operator for cfg substitution
const_StakeWeights == [n1 |-> 1, n2 |-> 1, n3 |-> 1, n4 |-> 1]


VARIABLES
    \* Repair state
    repairTarget,       \* repairTarget[n][s] = block hash to repair for node n, slot s
    sliceCount,         \* sliceCount[n][s][b] = number of slices in block b
    sliceHashes,        \* sliceHashes[n][s][b][t] = hash of slice t in block b
    collectedShreds,    \* collectedShreds[n][s][b][t][i] = shred i of slice t
    repairComplete,     \* repairComplete[n][s][b] = TRUE if block repair complete
    
    \* Repair functions state (Definition 19)
    sliceCountRequests, \* Pending getSliceCount requests
    sliceHashRequests,  \* Pending getSliceHash requests  
    shredRequests,      \* Pending getShred requests
    
    \* Node storage (what nodes have)
    nodeBlocks,         \* nodeBlocks[n][s][b] = block data if node has it
    nodeSlices,         \* nodeSlices[n][s][b][t] = slice data if node has it
    nodeShreds,         \* nodeShreds[n][s][b][t][i] = shred data if node has it
    
    \* Sampling state
    sampledNodes        \* Track sampled nodes for requests


vars == <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
          sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
          nodeSlices, nodeShreds, sampledNodes>>


\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================


\* Sample node based on stake (simplified from actual stake-weighted sampling)
SampleNode(excludeSet) ==
    LET availableNodes == Nodes \ (Byzantine \cup excludeSet)
    IN IF availableNodes = {} 
       THEN NULL
       ELSE CHOOSE n \in availableNodes : 
            \A m \in availableNodes : StakeWeights[n] >= StakeWeights[m]


\* Validate Merkle path (simplified)
ValidateMerklePath(data, path, root, position) ==
    \* In practice, would compute hash up the tree
    data # NULL /\ path # <<>> /\ root # NULL


\* Check if rightward hashes correspond to empty subtrees
ValidateEmptySubtrees(path) ==
    \* Simplified validation
    TRUE


\* Check if we have enough shreds to reconstruct slice
CanReconstructSlice(n, s, b, t) ==
    Cardinality({i \in 1..MaxShreds : collectedShreds[n][s][b][t][i] # NULL}) >= MinShreds


\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================


TypeOK ==
    /\ repairTarget \in [Nodes -> [Slots -> Blocks \cup {NULL}]]
    /\ sliceCount \in [Nodes -> [Slots -> [Blocks -> 0..100]]]
    /\ sliceHashes \in [Nodes -> [Slots -> [Blocks -> [0..100 -> STRING \cup {NULL}]]]]
    /\ collectedShreds \in [Nodes -> [Slots -> [Blocks -> [0..100 -> [1..MaxShreds -> STRING \cup {NULL}]]]]]
    /\ repairComplete \in [Nodes -> [Slots -> [Blocks -> BOOLEAN]]]
    /\ nodeBlocks \in [Nodes -> [Slots -> [Blocks -> STRING \cup {NULL}]]]
    /\ nodeSlices \in [Nodes -> [Slots -> [Blocks -> [0..100 -> STRING \cup {NULL}]]]]
    /\ nodeShreds \in [Nodes -> [Slots -> [Blocks -> [0..100 -> [1..MaxShreds -> STRING \cup {NULL}]]]]]


\* ============================================================================
\* INITIAL STATE
\* ============================================================================


Init ==
    /\ repairTarget = [n \in Nodes |-> [s \in Slots |-> NULL]]
    /\ sliceCount = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> 0]]]
    /\ sliceHashes = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> [t \in 0..100 |-> NULL]]]]
    /\ collectedShreds = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> 
                            [t \in 0..100 |-> [i \in 1..MaxShreds |-> NULL]]]]]
    /\ repairComplete = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ sliceCountRequests = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> {}]]]
    /\ sliceHashRequests = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> [t \in 0..100 |-> {}]]]]
    /\ shredRequests = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> 
                         [t \in 0..100 |-> [i \in 1..MaxShreds |-> {}]]]]]
    /\ nodeBlocks = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> NULL]]]
    /\ nodeSlices = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> [t \in 0..100 |-> NULL]]]]
    /\ nodeShreds = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> 
                      [t \in 0..100 |-> [i \in 1..MaxShreds |-> NULL]]]]]
    /\ sampledNodes = [n \in Nodes |-> {}]


\* ============================================================================
\* ALGORITHM 4: REPAIR ACTIONS
\* ============================================================================


\* Start repair for block b in slot s (Algorithm 4, line 1-2)
StartRepair(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = NULL
    /\ repairTarget' = [repairTarget EXCEPT ![n][s] = b]
    /\ sliceCount' = [sliceCount EXCEPT ![n][s][b] = 0]  \* k = ⊥ initially
    /\ UNCHANGED <<sliceHashes, collectedShreds, repairComplete, sliceCountRequests,
                   sliceHashRequests, shredRequests, nodeBlocks, nodeSlices, nodeShreds,
                   sampledNodes>>


\* Request slice count (Algorithm 4, line 3)
RequestSliceCount(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = b
    /\ sliceCount[n][s][b] = 0  \* k = ⊥
    /\ LET target == SampleNode(sliceCountRequests[n][s][b])
       IN /\ target # NULL
          /\ sliceCountRequests' = [sliceCountRequests EXCEPT ![n][s][b] = @ \cup {target}]
          /\ sampledNodes' = [sampledNodes EXCEPT ![n] = @ \cup {target}]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceHashRequests, shredRequests, nodeBlocks, nodeSlices, nodeShreds>>


\* Receive slice count response (getSliceCount)
ReceiveSliceCount(n, s, b, k, rk, pathk, provider) ==
    /\ n \in Nodes \ Byzantine
    /\ provider \in sliceCountRequests[n][s][b]
    /\ k > 0 /\ k <= 100
    /\ \* Validate that rk is last non-zero leaf
       ValidateMerklePath(rk, pathk, b, k)
    /\ ValidateEmptySubtrees(pathk)
    /\ sliceCount' = [sliceCount EXCEPT ![n][s][b] = k]
    /\ UNCHANGED <<repairTarget, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Request slice hash (Algorithm 4, line 5-6)
RequestSliceHash(n, s, b, t) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = b
    /\ sliceCount[n][s][b] > 0
    /\ t >= 1 /\ t <= sliceCount[n][s][b]
    /\ sliceHashes[n][s][b][t] = NULL  \* rt = ⊥
    /\ LET target == SampleNode(sliceHashRequests[n][s][b][t])
       IN /\ target # NULL
          /\ sliceHashRequests' = [sliceHashRequests EXCEPT ![n][s][b][t] = @ \cup {target}]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, shredRequests, nodeBlocks, nodeSlices, nodeShreds,
                   sampledNodes>>


\* Receive slice hash response (getSliceHash)
ReceiveSliceHash(n, s, b, t, rt, patht, provider) ==
    /\ n \in Nodes \ Byzantine
    /\ provider \in sliceHashRequests[n][s][b][t]
    /\ ValidateMerklePath(rt, patht, b, t)
    /\ sliceHashes' = [sliceHashes EXCEPT ![n][s][b][t] = rt]
    /\ UNCHANGED <<repairTarget, sliceCount, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Request shred (Algorithm 4, line 8-10)
RequestShred(n, s, b, t, i) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = b
    /\ sliceHashes[n][s][b][t] # NULL
    /\ i >= 1 /\ i <= MaxShreds
    /\ collectedShreds[n][s][b][t][i] = NULL
    /\ LET target == SampleNode(shredRequests[n][s][b][t][i])
       IN /\ target # NULL
          /\ shredRequests' = [shredRequests EXCEPT ![n][s][b][t][i] = @ \cup {target}]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, nodeBlocks, nodeSlices,
                   nodeShreds, sampledNodes>>


\* Receive shred response (getShred)
ReceiveShred(n, s, b, t, i, shredData, provider) ==
    /\ n \in Nodes \ Byzantine
    /\ provider \in shredRequests[n][s][b][t][i]
    /\ shredData # NULL
    /\ \* Validate shred against slice hash
       sliceHashes[n][s][b][t] # NULL
    /\ collectedShreds' = [collectedShreds EXCEPT ![n][s][b][t][i] = shredData]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Reconstruct slice when enough shreds collected
ReconstructSlice(n, s, b, t) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = b
    /\ CanReconstructSlice(n, s, b, t)
    /\ nodeSlices[n][s][b][t] = NULL
    /\ nodeSlices' = [nodeSlices EXCEPT ![n][s][b][t] = "reconstructed_slice"]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeShreds, sampledNodes>>


\* Complete block repair when all slices reconstructed
CompleteRepair(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ repairTarget[n][s] = b
    /\ sliceCount[n][s][b] > 0
    /\ ~repairComplete[n][s][b]
    /\ \* All slices reconstructed
       \A t \in 1..sliceCount[n][s][b] : nodeSlices[n][s][b][t] # NULL
    /\ repairComplete' = [repairComplete EXCEPT ![n][s][b] = TRUE]
    /\ nodeBlocks' = [nodeBlocks EXCEPT ![n][s][b] = "repaired_block"]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeSlices,
                   nodeShreds, sampledNodes>>


\* Node provides slice count to requester
ProvideSliceCount(provider, requester, s, b) ==
    /\ provider \in Nodes \ Byzantine
    /\ requester \in sliceCountRequests[requester][s][b]
    /\ nodeBlocks[provider][s][b] # NULL  \* Provider has the block
    /\ \E k \in 1..100, rk \in STRING, pathk \in Seq(STRING) :
        ReceiveSliceCount(requester, s, b, k, rk, pathk, provider)
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Node provides slice hash to requester
ProvideSliceHash(provider, requester, s, b, t) ==
    /\ provider \in Nodes \ Byzantine
    /\ requester \in sliceHashRequests[requester][s][b][t]
    /\ nodeSlices[provider][s][b][t] # NULL  \* Provider has the slice
    /\ \E rt \in STRING, patht \in Seq(STRING) :
        ReceiveSliceHash(requester, s, b, t, rt, patht, provider)
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Node provides shred to requester
ProvideShred(provider, requester, s, b, t, i) ==
    /\ provider \in Nodes \ Byzantine
    /\ requester \in shredRequests[requester][s][b][t][i]
    /\ nodeShreds[provider][s][b][t][i] # NULL  \* Provider has the shred
    /\ ReceiveShred(requester, s, b, t, i, nodeShreds[provider][s][b][t][i], provider)
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, nodeBlocks,
                   nodeSlices, nodeShreds, sampledNodes>>


\* Node stores block/slice/shred (simulating block creation)
StoreBlockData(n, s, b) ==
    /\ n \in Nodes
    /\ nodeBlocks[n][s][b] = NULL
    /\ nodeBlocks' = [nodeBlocks EXCEPT ![n][s][b] = "original_block"]
    /\ \* Store all slices and shreds
       \E k \in 1..10 :
           /\ nodeSlices' = [nodeSlices EXCEPT ![n][s][b] = 
                [t \in 0..100 |-> IF t <= k THEN "original_slice" ELSE NULL]]
           /\ nodeShreds' = [nodeShreds EXCEPT ![n][s][b] = 
                [t \in 0..100 |-> [i \in 1..MaxShreds |-> 
                    IF t <= k THEN "original_shred" ELSE NULL]]]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests, sampledNodes>>



\* Integration with main protocol flow
IntegrateWithProtocol ==
    /\ \* Repair triggers when finalization requires missing block
       \E n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
           /\ repairTarget[n][s] = NULL
           /\ \* Node observed certificate but missing block
              (notarCerts[n][s][b] \/ notarFallbackCerts[n][s][b])
           /\ nodeBlocks[n][s][b] = NULL
           /\ repairTarget' = [repairTarget EXCEPT ![n][s] = b]
    /\ UNCHANGED <<sliceCount, sliceHashes, collectedShreds, repairComplete,
                   sliceCountRequests, sliceHashRequests, shredRequests,
                   nodeBlocks, nodeSlices, nodeShreds, sampledNodes>>

\* Emit event after successful repair
EmitRepairCompleteEvent(n, s, b) ==
    /\ repairComplete[n][s][b]
    /\ \* Emit BlockEvent to Blokstor
       blockEvents' = [blockEvents EXCEPT ![n] = 
            Append(@, [type |-> "repaired", slot |-> s, block |-> b])]
    /\ UNCHANGED <<repairTarget, sliceCount, sliceHashes, collectedShreds,
                   repairComplete, sliceCountRequests, sliceHashRequests,
                   shredRequests, nodeBlocks, nodeSlices, nodeShreds, sampledNodes>>
                   
\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================


Next ==
    \/ \E n \in Nodes, s \in Slots, b \in Blocks :
        \/ StartRepair(n, s, b)
        \/ RequestSliceCount(n, s, b)
        \/ CompleteRepair(n, s, b)
        \/ StoreBlockData(n, s, b)
    \/ \E n \in Nodes, s \in Slots, b \in Blocks, t \in 1..100 :
        \/ RequestSliceHash(n, s, b, t)
        \/ ReconstructSlice(n, s, b, t)
    \/ \E n \in Nodes, s \in Slots, b \in Blocks, t \in 1..100, i \in 1..MaxShreds :
        RequestShred(n, s, b, t, i)
    \/ \E provider, requester \in Nodes, s \in Slots, b \in Blocks :
        ProvideSliceCount(provider, requester, s, b)
    \/ \E provider, requester \in Nodes, s \in Slots, b \in Blocks, t \in 1..100 :
        ProvideSliceHash(provider, requester, s, b, t)
    \/ \E provider, requester \in Nodes, s \in Slots, b \in Blocks, 
         t \in 1..100, i \in 1..MaxShreds :
        ProvideShred(provider, requester, s, b, t, i)


Spec == Init /\ [][Next]_vars


\* ============================================================================
\* INVARIANTS
\* ============================================================================


\* Repair targets are valid
RepairTargetsValid ==
    \A n \in Nodes \ Byzantine, s \in Slots :
        repairTarget[n][s] # NULL => repairTarget[n][s] \in Blocks


\* Slice count consistency
SliceCountConsistent ==
    \A n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
        sliceCount[n][s][b] > 0 => sliceCount[n][s][b] <= 100


\* Collected shreds valid
CollectedShredsValid ==
    \A n \in Nodes \ Byzantine, s \in Slots, b \in Blocks, t \in 0..100, i \in 1..MaxShreds :
        collectedShreds[n][s][b][t][i] # NULL => sliceHashes[n][s][b][t] # NULL


\* Repair completion valid
RepairCompletionValid ==
    \A n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
        repairComplete[n][s][b] =>
            /\ nodeBlocks[n][s][b] # NULL
            /\ sliceCount[n][s][b] > 0
            /\ \A t \in 1..sliceCount[n][s][b] : nodeSlices[n][s][b][t] # NULL


\* Eventually repair completes (liveness)
EventualRepairCompletion ==
    \A n \in Nodes \ Byzantine, s \in Slots, b \in Blocks :
        (repairTarget[n][s] = b /\ 
         \E provider \in Nodes : nodeBlocks[provider][s][b] # NULL) =>
            <>(repairComplete[n][s][b])


=============================================================================