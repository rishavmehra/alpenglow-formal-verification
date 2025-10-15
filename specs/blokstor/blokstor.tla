-------------------------------- MODULE blokstor --------------------------------
(*
 * Blokstor Implementation - Section 2.3, Definition 10
 * Manages storage of slices disseminated by Rotor protocol
 *)

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,              \* Set of all nodes
    Slots,              \* Set of slot numbers  
    MaxShreds,          \* Maximum shreds per slice (Γ)
    MinShreds,          \* Minimum shreds to reconstruct (γ)
    Byzantine,          \* Byzantine nodes
    NULL                \* Null value for uninitialized data

VARIABLES
    \* Core Blokstor state
    storedShreds,       \* storedShreds[n][s][t][i] = shred data at node n, slot s, slice t, index i
    sliceRoots,         \* sliceRoots[n][s][t] = Merkle root for slice t in slot s at node n
    slicesComplete,     \* slicesComplete[n][s][t] = TRUE if slice t complete at node n
    blocksComplete,     \* blocksComplete[n][s] = block if complete at node n
    
    \* Shred validation state
    validatedShreds,    \* validatedShreds[n][s][t][i] = TRUE if shred validated
    signatures,         \* signatures[n][s][t] = signature for slice t
    
    \* Events emitted
    blockEvents,        \* blockEvents[n] = sequence of Block events emitted
    
    \* Repair state
    repairRequests,     \* repairRequests[n][s] = set of blocks requested for repair
    repairedBlocks     \* repairedBlocks[n][s] = blocks obtained via repair

vars == <<storedShreds, sliceRoots, slicesComplete, blocksComplete,
          validatedShreds, signatures, blockEvents, repairRequests, repairedBlocks>>

\* ============================================================================
\* TYPE INVARIANTS
\* ============================================================================

ShredType == [
    slotNum: Slots,
    sliceIndex: 0..10,
    shredIndex: 1..MaxShreds,
    lastSliceFlag: BOOLEAN,
    merkleRoot: STRING,
    data: STRING,
    merklePath: Seq(STRING),
    signature: STRING
]

TypeOK ==
    /\ \A n \in Nodes, s \in Slots, t \in 0..10, i \in 1..MaxShreds :
        \/ storedShreds[n][s][t][i] = NULL
        \/ /\ storedShreds[n][s][t][i].slotNum \in Slots
           /\ storedShreds[n][s][t][i].sliceIndex \in 0..10
           /\ storedShreds[n][s][t][i].shredIndex \in 1..MaxShreds
           /\ storedShreds[n][s][t][i].lastSliceFlag \in BOOLEAN
    /\ \A n \in Nodes, s \in Slots, t \in 0..10 :
        sliceRoots[n][s][t] \in STRING \cup {NULL}
    /\ \A n \in Nodes, s \in Slots, t \in 0..10 :
        slicesComplete[n][s][t] \in BOOLEAN
    /\ \A n \in Nodes, s \in Slots :
        blocksComplete[n][s] \in STRING \cup {NULL}
    /\ \A n \in Nodes, s \in Slots, t \in 0..10, i \in 1..MaxShreds :
        validatedShreds[n][s][t][i] \in BOOLEAN
    /\ \A n \in Nodes, s \in Slots, t \in 0..10 :
        signatures[n][s][t] \in STRING \cup {NULL}
    /\ \A n \in Nodes :
        blockEvents[n] \in Seq([type: {"Block"}, slot: Slots, hash: STRING, parentHash: STRING])
    /\ \A n \in Nodes, s \in Slots :
        repairRequests[n][s] \in SUBSET STRING
    /\ \A n \in Nodes, s \in Slots :
        repairedBlocks[n][s] \in SUBSET STRING

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Get leader for slot s
GetLeader(s) == CHOOSE n \in Nodes \ Byzantine : TRUE

\* Validate Merkle path for shred
ValidateMerklePath(shred) ==
    \* Simplified - in practice would compute hash up the tree
    shred.merklePath # <<>> /\ shred.merkleRoot # NULL

\* Validate signature from leader
ValidateSignature(shred, leader) ==
    \* Simplified - check signature is from leader
    shred.signature # NULL

\* Check if we have enough shreds to reconstruct slice
CanReconstructSlice(node, slot, sliceIndex) ==
    Cardinality({i \in 1..MaxShreds : validatedShreds[node][slot][sliceIndex][i]}) >= MinShreds

\* Compute block hash from slice roots (Definition 4)
ComputeBlockHash(sliceRootSeq) ==
    \* Double-Merkle: hash of Merkle tree over slice roots
    IF Len(sliceRootSeq) = 0 THEN NULL
    ELSE "block_hash_" \o ToString(sliceRootSeq)

\* Extract parent hash from block data
ExtractParentHash(blockData) ==
    "parent_" \o blockData  \* Simplified

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ storedShreds = [n \in Nodes |-> [s \in Slots |-> [t \in 0..10 |-> [i \in 1..MaxShreds |-> NULL]]]]
    /\ sliceRoots = [n \in Nodes |-> [s \in Slots |-> [t \in 0..10 |-> NULL]]]
    /\ slicesComplete = [n \in Nodes |-> [s \in Slots |-> [t \in 0..10 |-> FALSE]]]
    /\ blocksComplete = [n \in Nodes |-> [s \in Slots |-> NULL]]
    /\ validatedShreds = [n \in Nodes |-> [s \in Slots |-> [t \in 0..10 |-> [i \in 1..MaxShreds |-> FALSE]]]]
    /\ signatures = [n \in Nodes |-> [s \in Slots |-> [t \in 0..10 |-> NULL]]]
    /\ blockEvents = [n \in Nodes |-> <<>>]
    /\ repairRequests = [n \in Nodes |-> [s \in Slots |-> {}]]
    /\ repairedBlocks = [n \in Nodes |-> [s \in Slots |-> {}]]

\* ============================================================================
\* ACTIONS (Definition 10 requirements)
\* ============================================================================

\* Receive and validate shred
ReceiveShred(node, shred) ==
    /\ node \in Nodes
    /\ shred.slotNum \in Slots
    /\ \* Check conditions from Definition 10 - slot is empty
       ~validatedShreds[node][shred.slotNum][shred.sliceIndex][shred.shredIndex]
    /\ ValidateMerklePath(shred)
    /\ ValidateSignature(shred, GetLeader(shred.slotNum))
    /\ \* Store shred
       storedShreds' = [storedShreds EXCEPT ![node][shred.slotNum][shred.sliceIndex][shred.shredIndex] = shred]
    /\ \* Mark as validated
       validatedShreds' = [validatedShreds EXCEPT ![node][shred.slotNum][shred.sliceIndex][shred.shredIndex] = TRUE]
    /\ \* Store root if first shred of slice
       IF sliceRoots[node][shred.slotNum][shred.sliceIndex] = NULL
       THEN /\ sliceRoots' = [sliceRoots EXCEPT ![node][shred.slotNum][shred.sliceIndex] = shred.merkleRoot]
            /\ signatures' = [signatures EXCEPT ![node][shred.slotNum][shred.sliceIndex] = shred.signature]
       ELSE UNCHANGED <<sliceRoots, signatures>>
    /\ UNCHANGED <<slicesComplete, blocksComplete, blockEvents, repairRequests, repairedBlocks>>

\* Reconstruct slice when enough shreds available
ReconstructSlice(node, slot, sliceIndex) ==
    /\ node \in Nodes
    /\ slot \in Slots
    /\ ~slicesComplete[node][slot][sliceIndex]
    /\ CanReconstructSlice(node, slot, sliceIndex)
    /\ slicesComplete' = [slicesComplete EXCEPT ![node][slot][sliceIndex] = TRUE]
    /\ UNCHANGED <<storedShreds, sliceRoots, blocksComplete, validatedShreds, 
                   signatures, blockEvents, repairRequests, repairedBlocks>>

\* Complete block when all slices ready
CompleteBlock(node, slot) ==
    /\ node \in Nodes
    /\ slot \in Slots
    /\ blocksComplete[node][slot] = NULL
    /\ \* Find last slice (with flag set)
       \E lastSlice \in 0..10 :
           /\ slicesComplete[node][slot][lastSlice]
           /\ \A t \in 0..lastSlice : slicesComplete[node][slot][t]
           /\ \* All slices up to last are complete
              LET sliceRootSeq == [i \in 0..lastSlice |-> sliceRoots[node][slot][i]]
                  blockHash == ComputeBlockHash(sliceRootSeq)
                  parentHash == ExtractParentHash("blockdata")  \* Simplified
              IN /\ blocksComplete' = [blocksComplete EXCEPT ![node][slot] = blockHash]
                 /\ blockEvents' = [blockEvents EXCEPT ![node] = 
                        Append(@, [type |-> "Block", slot |-> slot, 
                                  hash |-> blockHash, parentHash |-> parentHash])]
    /\ UNCHANGED <<storedShreds, sliceRoots, slicesComplete, validatedShreds,
                   signatures, repairRequests, repairedBlocks>>

\* Request repair for missing block
RequestRepair(node, slot, blockHash) ==
    /\ node \in Nodes
    /\ slot \in Slots
    /\ blocksComplete[node][slot] = NULL
    /\ blockHash \notin repairRequests[node][slot]
    /\ repairRequests' = [repairRequests EXCEPT ![node][slot] = @ \cup {blockHash}]
    /\ UNCHANGED <<storedShreds, sliceRoots, slicesComplete, blocksComplete,
                   validatedShreds, signatures, blockEvents, repairedBlocks>>

\* Store repaired block
StoreRepairedBlock(node, slot, blockHash) ==
    /\ node \in Nodes
    /\ slot \in Slots
    /\ blockHash \in repairRequests[node][slot]
    /\ blocksComplete' = [blocksComplete EXCEPT ![node][slot] = blockHash]
    /\ repairedBlocks' = [repairedBlocks EXCEPT ![node][slot] = @ \cup {blockHash}]
    /\ \* Emit event for repaired block
       blockEvents' = [blockEvents EXCEPT ![node] = 
            Append(@, [type |-> "Block", slot |-> slot, 
                      hash |-> blockHash, parentHash |-> "repaired_parent"])]
    /\ UNCHANGED <<storedShreds, sliceRoots, slicesComplete, validatedShreds,
                   signatures, repairRequests>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ \E node \in Nodes, slot \in Slots, slice \in 0..10, shredIdx \in 1..MaxShreds : 
        LET shred == [
            slotNum |-> slot,
            sliceIndex |-> slice,
            shredIndex |-> shredIdx,
            lastSliceFlag |-> (slice = 10),
            merkleRoot |-> "root_" \o ToString(slot) \o "_" \o ToString(slice),
            data |-> "data_" \o ToString(slot) \o "_" \o ToString(slice) \o "_" \o ToString(shredIdx),
            merklePath |-> <<"path1", "path2">>,
            signature |-> "sig_" \o ToString(slot) \o "_" \o ToString(slice)
        ] IN ReceiveShred(node, shred)
    \/ \E node \in Nodes, slot \in Slots, slice \in 0..10 : 
        ReconstructSlice(node, slot, slice)
    \/ \E node \in Nodes, slot \in Slots : CompleteBlock(node, slot)
    \/ \E node \in Nodes, slot \in Slots : 
        RequestRepair(node, slot, "hash_" \o ToString(slot))
    \/ \E node \in Nodes, slot \in Slots : 
        StoreRepairedBlock(node, slot, "hash_" \o ToString(slot))

Spec == Init /\ [][Next]_vars

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Only store first block per slot
UniqueBlockPerSlot ==
    \A n \in Nodes, s \in Slots :
        blocksComplete[n][s] # NULL => 
            \A e1, e2 \in DOMAIN blockEvents[n] :
                (blockEvents[n][e1].slot = s /\ blockEvents[n][e2].slot = s) =>
                    blockEvents[n][e1].hash = blockEvents[n][e2].hash

\* Validated shreds have proper structure
ValidatedShredsProper ==
    \A n \in Nodes, s \in Slots, t \in 0..10, i \in 1..MaxShreds :
        validatedShreds[n][s][t][i] => 
            storedShreds[n][s][t][i] # NULL

\* Complete slices have enough shreds
CompleteSlicesValid ==
    \A n \in Nodes, s \in Slots, t \in 0..10 :
        slicesComplete[n][s][t] => CanReconstructSlice(n, s, t)

\* State constraint for model checking
StateConstraint ==
    /\ \A n \in Nodes, s \in Slots : Len(blockEvents[n]) <= 3
    /\ \A n \in Nodes, s \in Slots : Cardinality(repairRequests[n][s]) <= 2

=============================================================================