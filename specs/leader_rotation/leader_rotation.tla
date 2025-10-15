-------------------------- MODULE leader_rotation --------------------------
(*
 * Corrected formal verification of Alpenglow's leader rotation and window management
 * Based on Section 2.7 (Block Creation), Algorithm 3, and Section 1.5 (Model)
 * 
 * Key corrections:
 * - Fixed optimistic creation timing vs ParentReady
 * - Corrected parent switching logic (once per window, first slot only)
 * - Aligned with Algorithm 3 flow from whitepaper
 * - Fixed window completion to allow skipped slots
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS 
    Validators,         \* Set of all validator nodes
    Slots,             \* Set of slot numbers  
    WindowSize,        \* Number of consecutive slots per leader window
    Byzantine,         \* Set of Byzantine validators
    MaxBlocks          \* Maximum blocks for model checking

\* Stake distribution for leader selection (VRF probability)
StakeWeight == [v1 |-> 30, v2 |-> 30, v3 |-> 25, v4 |-> 15]

VARIABLES
    \* Leader assignment and windows
    leaders,           \* leaders[s] = designated leader for slot s
    currentSlot,       \* Current active slot number
    windowStart,       \* windowStart[s] = first slot of window containing s
    
    \* Block creation and relationships  
    blocks,            \* blocks[s] = block created for slot s (if any)
    parents,           \* parents[s] = parent block hash for slot s
    parentReady,       \* parentReady[v][s] = parent ready event emitted by v for slot s
    parentReadyHash,   \* parentReadyHash[v][s] = parent hash determined by ParentReady
    
    \* Optimistic creation state
    optimistic,        \* optimistic[s] = TRUE if block created optimistically
    parentSwitched,    \* parentSwitched[s] = TRUE if parent was switched for slot s
    originalParent,    \* originalParent[s] = initial parent before switch
    
    \* Protocol state
    blockCreated,      \* blockCreated[s] = TRUE if block is created for slot s
    windowComplete,    \* windowComplete[w] = TRUE if window w is complete
    handoffReady       \* handoffReady[s] = TRUE if handoff ready for next window

vars == <<leaders, currentSlot, windowStart, blocks, parents, parentReady,
          parentReadyHash, optimistic, parentSwitched, originalParent, 
          blockCreated, windowComplete, handoffReady>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Deterministic leader selection using VRF (simplified as hash-based)
\* Leaders are assigned per window, not per slot
SelectLeader(slot) ==
    LET windowStartSlot == ((slot - 1) \div WindowSize) * WindowSize + 1
        validatorList == CHOOSE seq \in [1..Cardinality(Validators) -> Validators] :
                         \A v \in Validators : \E i \in 1..Cardinality(Validators) : seq[i] = v
        windowIndex == ((windowStartSlot - 1) \div WindowSize) + 1
        index == 1 + ((windowIndex - 1) % Cardinality(Validators))
    IN validatorList[index]

\* Get the first slot of the window containing slot s
GetWindowStart(s) ==
    ((s - 1) \div WindowSize) * WindowSize + 1

\* Get all slots in the same window as slot s  
GetWindowSlots(s) ==
    LET start == GetWindowStart(s)
    IN {i \in Slots : start <= i /\ i < start + WindowSize}

\* Check if slot s is the first slot of its window
IsFirstSlotInWindow(s) ==
    s = GetWindowStart(s)

\* Generate unique block identifier for slot s with given parent
CreateBlockId(s, parentHash) ==
    "block_" \o ToString(s) \o "_" \o ToString(parentHash)

\* ============================================================================
\* TYPE INVARIANTS
\* ============================================================================

TypeOK ==
    /\ leaders \in [Slots -> Validators]
    /\ currentSlot \in 0..Cardinality(Slots) + 1
    /\ windowStart \in [Slots -> 1..Cardinality(Slots)]
    /\ blocks \in [Slots -> STRING \cup {"none"}]
    /\ parents \in [Slots -> STRING \cup {"none", "genesis"}]
    /\ parentReady \in [Validators -> [Slots -> BOOLEAN]]
    /\ parentReadyHash \in [Validators -> [Slots -> STRING \cup {"none", "genesis"}]]
    /\ optimistic \in [Slots -> BOOLEAN]
    /\ parentSwitched \in [Slots -> BOOLEAN]
    /\ originalParent \in [Slots -> STRING \cup {"none", "genesis"}]
    /\ blockCreated \in [Slots -> BOOLEAN]
    /\ windowComplete \in [1..10 -> BOOLEAN]  
    /\ handoffReady \in [Slots -> BOOLEAN]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ leaders = [s \in Slots |-> SelectLeader(s)]
    /\ currentSlot = 1
    /\ windowStart = [s \in Slots |-> GetWindowStart(s)]
    /\ blocks = [s \in Slots |-> "none"]
    /\ parents = [s \in Slots |-> "none"]
    /\ parentReady = [v \in Validators |-> [s \in Slots |-> FALSE]]
    /\ parentReadyHash = [v \in Validators |-> [s \in Slots |-> "none"]]
    /\ optimistic = [s \in Slots |-> FALSE]
    /\ parentSwitched = [s \in Slots |-> FALSE]
    /\ originalParent = [s \in Slots |-> "none"]
    /\ blockCreated = [s \in Slots |-> FALSE]
    /\ windowComplete = [w \in 1..10 |-> FALSE]
    /\ handoffReady = [s \in Slots |-> FALSE]

\* ============================================================================
\* ACTIONS (CORRECTED)
\* ============================================================================

\* ParentReady event: leader observes certificates and determines parent
\* SIMPLIFIED: Use immediate predecessor or genesis
EmitParentReady(v, s) ==
    /\ v \in Validators \ Byzantine
    /\ v = leaders[s]  
    /\ IsFirstSlotInWindow(s)  \* Only for first slot of window
    /\ ~parentReady[v][s]
    /\ \* Leader has observed necessary certificates to determine parent
       IF s = 1 THEN TRUE  \* Genesis case
       ELSE \E prevSlot \in Slots : prevSlot < s /\ blockCreated[prevSlot]
    /\ LET determinedParent == IF s = 1 THEN "genesis"
                              ELSE IF s > 1 /\ blockCreated[s-1] THEN blocks[s-1]
                              ELSE "genesis"
       IN /\ parentReady' = [parentReady EXCEPT ![v][s] = TRUE]
          /\ parentReadyHash' = [parentReadyHash EXCEPT ![v][s] = determinedParent]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, blocks, parents, optimistic,
                   parentSwitched, originalParent, blockCreated, windowComplete, handoffReady>>

\* Optimistic block creation: leader starts before ParentReady (Algorithm 3, lines 1-6)
\* FINAL FIX: Only create optimistic blocks when safe to do so
CreateOptimisticBlock(s) ==
    /\ leaders[s] \notin Byzantine
    /\ s \in Slots
    /\ currentSlot >= s
    /\ ~blockCreated[s]
    /\ IsFirstSlotInWindow(s)  \* Only first slot can be optimistic
    /\ ~parentReady[leaders[s]][s]  \* ParentReady not yet available
    /\ \* CRITICAL: Only proceed if we can safely determine a parent
       \/ s = 1  \* Genesis case is always safe
       \/ (s > 1 /\ blockCreated[s-1] /\ ~optimistic[s-1])  \* Previous slot exists and is stable
       \/ (s > 1 /\ blockCreated[s-1] /\ optimistic[s-1] /\ 
           parentReady[leaders[GetWindowStart(s-1)]][GetWindowStart(s-1)] /\ 
           (parentReadyHash[leaders[GetWindowStart(s-1)]][GetWindowStart(s-1)] = originalParent[s-1] \/
            parentSwitched[s-1]))  \* Previous slot is optimistic but resolved
    /\ LET parentHash == IF s = 1 THEN "genesis" 
                         ELSE IF blockCreated[s-1] THEN blocks[s-1]
                         ELSE "genesis"
       IN /\ blocks' = [blocks EXCEPT ![s] = CreateBlockId(s, parentHash)]
          /\ parents' = [parents EXCEPT ![s] = parentHash]
          /\ originalParent' = [originalParent EXCEPT ![s] = parentHash]
          /\ optimistic' = [optimistic EXCEPT ![s] = TRUE]
          /\ blockCreated' = [blockCreated EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, parentReady, parentReadyHash,
                   parentSwitched, windowComplete, handoffReady>>

\* Parent switching: change parent during optimistic creation (Algorithm 3, lines 7-9)
\* CORRECTED: Can happen after ParentReady if parent differs from optimistic choice
\* and no subsequent blocks have been created yet
SwitchParent(s) ==
    /\ leaders[s] \notin Byzantine
    /\ optimistic[s]  \* Block was created optimistically
    /\ ~parentSwitched[s]  \* Can only switch once per window
    /\ IsFirstSlotInWindow(s)  \* Only in first slot of window
    /\ parentReady[leaders[s]][s]  \* ParentReady now available
    /\ \* No subsequent blocks in the window have been created yet
       \A nextSlot \in GetWindowSlots(s) : nextSlot <= s \/ ~blockCreated[nextSlot]
    /\ LET readyParent == parentReadyHash[leaders[s]][s]
       IN /\ readyParent # originalParent[s]  \* ParentReady determined different parent
          /\ blocks' = [blocks EXCEPT ![s] = CreateBlockId(s, readyParent)]
          /\ parents' = [parents EXCEPT ![s] = readyParent]
          /\ parentSwitched' = [parentSwitched EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, parentReady, parentReadyHash,
                   optimistic, originalParent, blockCreated, windowComplete, handoffReady>>

\* Normal block creation: create block after ParentReady (Algorithm 3, lines 10-13)
CreateNormalBlock(s) ==
    /\ leaders[s] \notin Byzantine
    /\ s \in Slots
    /\ currentSlot >= s
    /\ ~blockCreated[s]
    /\ IsFirstSlotInWindow(s)  \* First slot of window
    /\ parentReady[leaders[s]][s]  \* ParentReady event available
    /\ ~optimistic[s]  \* Not created optimistically
    /\ LET parentHash == parentReadyHash[leaders[s]][s]
       IN /\ blocks' = [blocks EXCEPT ![s] = CreateBlockId(s, parentHash)]
          /\ parents' = [parents EXCEPT ![s] = parentHash]
          /\ blockCreated' = [blockCreated EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, parentReady, parentReadyHash,
                   optimistic, parentSwitched, originalParent, windowComplete, handoffReady>>

\* Create subsequent blocks in window (Algorithm 3, lines 14-16)
\* CORRECTED: Only create after first slot's parent is finalized (no more switching possible)
CreateSubsequentBlock(s) ==
    /\ leaders[s] \notin Byzantine
    /\ s \in Slots
    /\ currentSlot >= s
    /\ ~blockCreated[s]
    /\ ~IsFirstSlotInWindow(s)  \* Not first slot in window
    /\ LET prevSlot == s - 1
           windowFirstSlot == GetWindowStart(s)
       IN /\ prevSlot \in Slots
          /\ blockCreated[prevSlot]  \* Previous slot has block
          /\ leaders[prevSlot] = leaders[s]  \* Same leader (within window)
          /\ \* First slot's parent must be finalized (no more switching possible)
             (parentReady[leaders[windowFirstSlot]][windowFirstSlot] \/ 
              ~optimistic[windowFirstSlot])
          /\ parents' = [parents EXCEPT ![s] = blocks[prevSlot]]
          /\ blocks' = [blocks EXCEPT ![s] = CreateBlockId(s, blocks[prevSlot])]
          /\ blockCreated' = [blockCreated EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, parentReady, parentReadyHash,
                   optimistic, parentSwitched, originalParent, windowComplete, handoffReady>>

\* Complete leader window - CORRECTED: doesn't require ALL slots to have blocks
CompleteWindow(s) ==
    /\ IsFirstSlotInWindow(s)
    /\ leaders[s] \notin Byzantine  \* Only correct leaders complete windows
    /\ \* Window is complete if leader has finished their assigned window
       \A slot \in GetWindowSlots(s) : 
           slot <= currentSlot  \* All slots in window have been processed
    /\ LET windowNum == GetWindowStart(s)
       IN /\ windowComplete' = [windowComplete EXCEPT ![windowNum] = TRUE]
          /\ handoffReady' = [handoffReady EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, blocks, parents, parentReady,
                   parentReadyHash, optimistic, parentSwitched, originalParent, blockCreated>>

\* Advance to next slot
AdvanceSlot ==
    /\ currentSlot \in Slots
    /\ LET remaining == {s \in Slots : s > currentSlot}
       IN remaining # {}
    /\ currentSlot' = CHOOSE s \in Slots : 
        s > currentSlot /\ \A t \in Slots : t > currentSlot => s <= t
    /\ UNCHANGED <<leaders, windowStart, blocks, parents, parentReady, parentReadyHash,
                   optimistic, parentSwitched, originalParent, blockCreated, 
                   windowComplete, handoffReady>>

\* Byzantine leader behavior (can create invalid blocks)
ByzantineCreateBlock(s) ==
    /\ leaders[s] \in Byzantine
    /\ s \in Slots
    /\ currentSlot >= s
    /\ blocks' = [blocks EXCEPT ![s] = "byzantine_block_" \o ToString(s)]
    /\ parents' = [parents EXCEPT ![s] = "byzantine_parent"]
    /\ blockCreated' = [blockCreated EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<leaders, currentSlot, windowStart, parentReady, parentReadyHash,
                   optimistic, parentSwitched, originalParent, windowComplete, handoffReady>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ AdvanceSlot
    \/ \E s \in Slots :
        \/ CreateOptimisticBlock(s)
        \/ CreateNormalBlock(s)
        \/ CreateSubsequentBlock(s)
        \/ SwitchParent(s)
        \/ CompleteWindow(s)
        \/ ByzantineCreateBlock(s)
    \/ \E v \in Validators, s \in Slots :
        EmitParentReady(v, s)

\* ============================================================================
\* INVARIANTS (SAFETY PROPERTIES) - CORRECTED
\* ============================================================================

\* Leaders are correctly assigned by VRF within windows
ValidLeaderAssignment ==
    \A s \in Slots : leaders[s] = SelectLeader(s)

\* Window slots have consistent leader assignment
WindowConsistency ==
    \A s \in Slots :
        \A s2 \in GetWindowSlots(s) : leaders[s] = leaders[s2]

\* Parent-child relationship is maintained (allowing genesis)
ParentChildRelationship ==
    \A s \in Slots :
        blockCreated[s] => 
            (parents[s] = "genesis" \/ parents[s] = "byzantine_parent" \/
             \E s2 \in Slots : s2 < s /\ blocks[s2] = parents[s])

\* Optimistic creation safety: can only switch parent once and only in first slot
OptimisticCreationSafety ==
    \A s \in Slots :
        parentSwitched[s] => (optimistic[s] /\ IsFirstSlotInWindow(s))

\* Each window has exactly one leader
SingleLeaderPerWindow ==
    \A s1, s2 \in Slots :
        (GetWindowStart(s1) = GetWindowStart(s2)) => (leaders[s1] = leaders[s2])

\* Handoff only happens after window completion
CorrectHandoff ==
    \A s \in Slots :
        handoffReady[s] => 
            (IsFirstSlotInWindow(s) /\ windowComplete[GetWindowStart(s)])

\* ParentReady determines parent consistently
ParentReadyConsistency ==
    \A v \in Validators \ Byzantine, s \in Slots :
        parentReady[v][s] => parentReadyHash[v][s] # "none"

\* Parent switching only happens when ParentReady differs from optimistic choice
ParentSwitchingCorrectness ==
    \A s \in Slots :
        parentSwitched[s] => 
            (parentReady[leaders[s]][s] /\ 
             parentReadyHash[leaders[s]][s] # originalParent[s])

\* State constraint for model checking
StateConstraint ==
    /\ currentSlot <= Cardinality(Slots) + 1
    /\ Cardinality({s \in Slots : blockCreated[s]}) <= MaxBlocks

\* ============================================================================
\* SPECIFICATION
\* ============================================================================

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* TEMPORAL PROPERTIES (LIVENESS) - CORRECTED
\* ============================================================================

\* Eventually all processable slots in a window get processed if leader is correct
WindowEventuallyComplete ==
    \A s \in Slots :
        (leaders[s] \notin Byzantine /\ currentSlot >= GetWindowStart(s) + WindowSize - 1) ~>
            windowComplete[GetWindowStart(s)]

\* Parent ready eventually leads to block creation (for first slot)
ParentReadyLeadsToBlock ==
    \A v \in Validators \ Byzantine, s \in Slots :
        (parentReady[v][s] /\ v = leaders[s] /\ currentSlot >= s /\ IsFirstSlotInWindow(s)) 
        ~> blockCreated[s]

\* Optimistic blocks eventually get parent resolution
OptimisticResolution ==
    \A s \in Slots :
        (optimistic[s] /\ leaders[s] \notin Byzantine) ~>
            (parentReady[leaders[s]][s] \/ blockCreated[s])

ByzantineFaultTolerance ==
    Cardinality(Byzantine) * 5 < Cardinality(Validators)  \* < 20%

=============================================================================
\* Modification History
\* Corrected for Alpenglow leader rotation and window management verification
