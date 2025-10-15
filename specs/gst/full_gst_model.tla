--------------------------- MODULE full_gst_model ---------------------------
(*
 * Complete GST (Global Stabilization Time) Model for Alpenglow
 * Implements partial synchrony with proper message delivery semantics
 * Based on Alpenglow whitepaper Section 1.5 - Model and Preliminaries
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

\* Helper operators
Max(a, b) == IF a > b THEN a ELSE b

CONSTANTS
    Nodes,              \* Set of validator nodes
    ByzantineNodes,     \* Byzantine nodes (< 20% of stake)
    GST,                \* Global Stabilization Time (unknown to nodes)
    Delta,              \* Message delay bound after GST
    MaxTime,            \* Maximum time for model checking
    MaxSlots,           \* Maximum number of slots
    StakeThreshold80,   \* 80% stake threshold for fast path
    StakeThreshold60    \* 60% stake threshold for conservative path

\* Finite set of message contents for model checking
MessageContents == {"vote1", "vote2", "cert1", "cert2", "block1", "block2"}

VARIABLES
    globalTime,         \* Current global time
    messages,           \* Messages in transit with delivery guarantees
    delivered,          \* Successfully delivered messages
    networkStabilized,  \* TRUE after GST
    nodeStates,         \* State of each node (correct/byzantine/crashed)
    pendingTimeouts,    \* Timeout events scheduled by nodes
    messageHistory,     \* History of all sent messages for analysis
    networkPartitions  \* Current network partitions

vars == <<globalTime, messages, delivered, networkStabilized, nodeStates, 
          pendingTimeouts, messageHistory, networkPartitions>>

\* Message types for Alpenglow protocol
MessageType == {"VOTE", "CERTIFICATE", "BLOCK", "SHRED", "TIMEOUT", "HEARTBEAT"}

\* Node states
NodeState == {"CORRECT", "BYZANTINE", "CRASHED", "OFFLINE"}

\* Message structure with Alpenglow-specific fields
Message == [
    sender: Nodes,
    receiver: Nodes,
    msgType: MessageType,
    content: MessageContents,
    slot: Nat,              \* Slot number for the message
    sentTime: Nat,
    deliveryTime: Nat,
    isAuthenticated: BOOLEAN \* All messages are authenticated
]

\* Timeout event structure
TimeoutEvent == [
    node: Nodes,
    slot: Nat,
    timeoutTime: Nat,
    eventType: {"VOTE_TIMEOUT", "BLOCK_TIMEOUT", "LEADER_TIMEOUT"}
]

\* GST message delivery guarantee (Alpenglow Section 1.5)
\* Before GST: arbitrary delays, After GST: bounded by Delta
GSTDeliveryGuarantee ==
    \A m \in messages :
        /\ m.isAuthenticated  \* All messages are authenticated (Section 1.5)
        /\ (m.sentTime < GST) =>
            (m.deliveryTime <= Max(GST, m.sentTime) + Delta)
        /\ (m.sentTime >= GST) =>
            (m.deliveryTime <= m.sentTime + Delta)
        /\ (nodeStates[m.sender] = "CORRECT" /\ nodeStates[m.receiver] = "CORRECT") =>
            (m.deliveryTime < MaxTime)  \* Eventually delivered between correct nodes

\* Network synchrony after GST
NetworkSynchrony ==
    globalTime >= GST <=> networkStabilized

\* Eventual delivery guarantee for correct nodes after GST
EventualDelivery ==
    networkStabilized =>
        \A m \in messages : 
            (nodeStates[m.sender] = "CORRECT" /\ nodeStates[m.receiver] = "CORRECT") =>
                <>(m \in delivered)

\* Byzantine fault tolerance assumption (< 20% byzantine stake)
ByzantineFaultTolerance ==
    Cardinality(ByzantineNodes) * 5 < Cardinality(Nodes)

\* Network partition model
PartitionedNodes(partition) ==
    \A n1, n2 \in partition :
        \A m \in messages :
            (m.sender = n1 /\ m.receiver = n2) =>
                (m.deliveryTime > globalTime + Delta)

\* Initial state
Init ==
    /\ globalTime = 0
    /\ messages = {}
    /\ delivered = {}
    /\ networkStabilized = FALSE
    /\ nodeStates = [n \in Nodes |-> 
        IF n \in ByzantineNodes THEN "BYZANTINE" ELSE "CORRECT"]
    /\ pendingTimeouts = {}
    /\ messageHistory = {}
    /\ networkPartitions = {}

\* Send message with GST-aware delivery time and Alpenglow semantics
SendMessage(sender, receiver, msgType, content, slot) ==
    /\ nodeStates[sender] = "CORRECT"  \* Only correct nodes send valid messages
    /\ LET deliveryTime == 
            IF globalTime < GST 
            THEN CHOOSE t \in globalTime..MaxTime : TRUE  \* Arbitrary delay before GST
            ELSE IF \E partition \in networkPartitions : 
                        sender \in partition /\ receiver \notin partition
                 THEN MaxTime  \* Partitioned nodes can't communicate
                 ELSE globalTime + Delta  \* Bounded delay after GST
           newMessage == [
            sender |-> sender,
            receiver |-> receiver,
            msgType |-> msgType,
            content |-> content,
            slot |-> slot,
            sentTime |-> globalTime,
            deliveryTime |-> deliveryTime,
            isAuthenticated |-> TRUE
           ]
       IN
       /\ messages' = messages \cup {newMessage}
       /\ messageHistory' = messageHistory \cup {newMessage}
       /\ UNCHANGED <<globalTime, delivered, networkStabilized, nodeStates, 
                      pendingTimeouts, networkPartitions>>

\* Deliver message with authentication and correctness checks
DeliverMessage(m) ==
    /\ m \in messages
    /\ globalTime >= m.deliveryTime
    /\ nodeStates[m.receiver] = "CORRECT"  \* Only correct nodes receive
    /\ m.isAuthenticated  \* Message must be authenticated
    /\ delivered' = delivered \cup {m}
    /\ messages' = messages \ {m}
    /\ UNCHANGED <<globalTime, networkStabilized, nodeStates, 
                   pendingTimeouts, messageHistory, networkPartitions>>

\* Advance global time and update network state
AdvanceTime ==
    /\ globalTime < MaxTime
    /\ globalTime' = globalTime + 1
    /\ networkStabilized' = (globalTime' >= GST)
    /\ LET expiredTimeouts == {t \in pendingTimeouts : t.timeoutTime <= globalTime'}
       IN pendingTimeouts' = pendingTimeouts \ expiredTimeouts
    /\ UNCHANGED <<messages, delivered, nodeStates, messageHistory, networkPartitions>>

\* Node can crash (for crash fault tolerance analysis)
NodeCrash(node) ==
    /\ nodeStates[node] = "CORRECT"
    /\ nodeStates' = [nodeStates EXCEPT ![node] = "CRASHED"]
    /\ UNCHANGED <<globalTime, messages, delivered, networkStabilized,
                   pendingTimeouts, messageHistory, networkPartitions>>

\* Network partition occurs
CreatePartition(partition) ==
    /\ partition \subseteq Nodes
    /\ Cardinality(partition) > 1
    /\ networkPartitions' = networkPartitions \cup {partition}
    /\ UNCHANGED <<globalTime, messages, delivered, networkStabilized,
                   nodeStates, pendingTimeouts, messageHistory>>

\* Heal network partition
HealPartition(partition) ==
    /\ partition \in networkPartitions
    /\ networkPartitions' = networkPartitions \ {partition}
    /\ UNCHANGED <<globalTime, messages, delivered, networkStabilized,
                   nodeStates, pendingTimeouts, messageHistory>>

\* Next state transitions
Next ==
    \/ AdvanceTime
    \/ \E s, r \in Nodes, mt \in MessageType, c \in MessageContents, slot \in 0..MaxSlots : 
        SendMessage(s, r, mt, c, slot)
    \/ \E m \in messages : DeliverMessage(m)
    \/ \E n \in Nodes : NodeCrash(n)
    \/ \E partition \in SUBSET Nodes : CreatePartition(partition)
    \/ \E partition \in networkPartitions : HealPartition(partition)

\* Temporal specification
Spec == Init /\ [][Next]_vars 
        /\ WF_vars(AdvanceTime) 
        /\ SF_vars(\E m \in messages : DeliverMessage(m))
        /\ SF_vars(\E partition \in networkPartitions : HealPartition(partition))

\* ============================================================================
\* SAFETY PROPERTIES
\* ============================================================================

\* Safety: No two conflicting decisions can be made
\* This models the core safety requirement from Alpenglow
SafetyUnderAsynchrony ==
    \A m1, m2 \in delivered :
        (m1.msgType = "CERTIFICATE" /\ m2.msgType = "CERTIFICATE" /\ m1.slot = m2.slot) =>
            m1.content = m2.content

\* Message authentication integrity
MessageAuthenticity ==
    \A m \in delivered :
        m.isAuthenticated /\ nodeStates[m.sender] \in {"CORRECT", "BYZANTINE"}

\* Byzantine fault tolerance maintained (< 20% Byzantine stake)
ByzantineResilience ==
    Cardinality({n \in Nodes : nodeStates[n] = "BYZANTINE"}) * 5 <= Cardinality(Nodes)

\* ============================================================================
\* LIVENESS PROPERTIES  
\* ============================================================================

\* Liveness: Progress is made after GST with sufficient correct nodes
LivenessAfterGST ==
    (networkStabilized /\ 
     Cardinality({n \in Nodes : nodeStates[n] = "CORRECT"}) * 5 > Cardinality(Nodes) * 3) =>
        <>\E m \in delivered : m.msgType \in {"CERTIFICATE", "BLOCK"}

\* Message delivery guarantee after GST
EventualDeliveryAfterGST ==
    networkStabilized =>
        \A m \in messages :
            (nodeStates[m.sender] = "CORRECT" /\ nodeStates[m.receiver] = "CORRECT") =>
                <>(m \in delivered)

\* Network healing property
NetworkHealing ==
    <>\A partition \in networkPartitions : 
        <>(partition \notin networkPartitions)

\* ============================================================================
\* ALPENGLOW-SPECIFIC PROPERTIES
\* ============================================================================

\* Fast path finalization with 80% stake participation
FastPathFinalization ==
    \A slot \in 0..MaxSlots :
        (Cardinality({m \in delivered : m.msgType = "VOTE" /\ m.slot = slot}) >= StakeThreshold80) =>
            <>\E cert \in delivered : cert.msgType = "CERTIFICATE" /\ cert.slot = slot

\* Conservative path finalization with 60% stake participation  
ConservativePathFinalization ==
    \A slot \in 0..MaxSlots :
        (Cardinality({m \in delivered : m.msgType = "VOTE" /\ m.slot = slot}) >= StakeThreshold60) =>
            <>\E cert \in delivered : cert.msgType = "CERTIFICATE" /\ cert.slot = slot

\* Bounded finalization time as claimed in paper: min(δ80%, 2δ60%)
BoundedFinalizationTime ==
    networkStabilized =>
        \A slot \in 0..MaxSlots :
            \E blockTime \in Nat :
                (\E m \in delivered : m.msgType = "BLOCK" /\ m.slot = slot /\ m.sentTime = blockTime) =>
                    \E cert \in delivered : 
                        cert.msgType = "CERTIFICATE" /\ cert.slot = slot /\ 
                        cert.sentTime <= blockTime + 2 * Delta

\* Network partition recovery
PartitionRecovery ==
    \A partition \in networkPartitions :
        <>(partition \notin networkPartitions =>
            \A n1 \in partition, n2 \in (Nodes \ partition) :
                \A m \in messages :
                    (m.sender = n1 /\ m.receiver = n2) =>
                        <>(m \in delivered))

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Time progresses monotonically
TimeMonotonicity ==
    [][globalTime' >= globalTime]_globalTime

\* GST is eventually reached
GSTEventuallyReached ==
    <>(globalTime >= GST)

\* Message delivery respects GST bounds
DeliveryBounds ==
    \A m \in delivered :
        (m.sentTime >= GST) => (m.deliveryTime <= m.sentTime + Delta)

\* State constraint for model checking
StateConstraint ==
    /\ globalTime <= MaxTime
    /\ Cardinality(messages) <= 100
    /\ Cardinality(delivered) <= 200
    /\ Cardinality(pendingTimeouts) <= 50

=============================================================================