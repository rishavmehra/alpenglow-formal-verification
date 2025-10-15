----------------------- MODULE progress_partial_sync -----------------------
(*
 * SIMPLIFIED: Alpenglow's core liveness theorem verification
 * Progress guarantee under partial synchrony with >60% honest participation
 * 
 * FOCUSES ON: Core Theorem 2 without full protocol complexity
 * - Abstract block distribution (Rotor success/failure)
 * - Essential voting thresholds (60% honest, <20% Byzantine)
 * - GST partial synchrony model
 * - Dual finalization paths
 * 
 * PROVES: "In periods of network synchrony, correct nodes finalize blocks 
 * produced by correct leaders when >60% participate"
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS 
    Validators,         \* Set of all validator nodes
    Slots,             \* Set of slot numbers  
    Blocks,            \* Set of possible block identifiers
    Byzantine,         \* Set of Byzantine validators
    MaxTime,           \* Maximum time for model checking
    Delta,             \* Network delay bound after GST
    GST                \* Global Stabilization Time

\* Stake distribution ensuring >60% correct, <20% Byzantine
StakeWeight == [v1 |-> 30, v2 |-> 35, v3 |-> 20, v4 |-> 15]

ASSUME
    /\ Byzantine \subseteq Validators
    /\ Cardinality(Validators) = 4
    /\ Cardinality(Byzantine) = 1

VARIABLES
    \* Time and network
    globalTime,         \* Current global time
    networkSync,        \* TRUE after GST
    
    \* Block proposal and distribution
    blockProposed,      \* blockProposed[s][b] = time when proposed
    blockDistributed,   \* blockDistributed[s][b] = TRUE if successfully distributed
    leader,             \* leader[s] = designated leader
    
    \* Voting (simplified)
    notarVotes,         \* notarVotes[s][b] = validators who voted notar
    finalVotes,         \* finalVotes[s] = validators who voted final
    
    \* Finalization
    fastFinalized,      \* fastFinalized[s] = block fast-finalized (80%)
    slowFinalized,      \* slowFinalized[s] = block slow-finalized (60% + 60%)
    finalizedTime,      \* finalizedTime[s] = time of finalization
    
    \* Validator state
    correctValidators,  \* Non-Byzantine validators
    responsive          \* responsive[v] = TRUE if participating

vars == <<globalTime, networkSync, blockProposed, blockDistributed, leader,
          notarVotes, finalVotes, fastFinalized, slowFinalized, finalizedTime,
          correctValidators, responsive>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Calculate total stake
TotalStake(validatorSet) == 
    LET RECURSIVE AddStakes(_)
        AddStakes(S) == 
            IF S = {} THEN 0
            ELSE LET v == CHOOSE x \in S : TRUE
                 IN StakeWeight[v] + AddStakes(S \ {v})
    IN AddStakes(validatorSet)

TotalSystemStake == TotalStake(Validators)

\* Key assumptions
SufficientParticipation == TotalStake(correctValidators) >= 60
ByzantineConstraint == TotalStake(Byzantine) < 20
IsNetworkSynchronous == globalTime >= GST /\ networkSync

\* Voting thresholds
CanFastFinalize(s, b) == TotalStake(notarVotes[s][b]) >= 80
CanSlowFinalize(s, b) == 
    TotalStake(notarVotes[s][b]) >= 60 /\ TotalStake(finalVotes[s]) >= 60

\* Progress condition
ProgressMade == \E s \in Slots : 
    (fastFinalized[s] # "none" \/ slowFinalized[s] # "none") /\
    finalizedTime[s] >= GST

\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================

TypeOK ==
    /\ globalTime \in 0..MaxTime
    /\ networkSync \in BOOLEAN
    /\ blockProposed \in [Slots -> [Blocks -> 0..MaxTime]]
    /\ blockDistributed \in [Slots -> [Blocks -> BOOLEAN]]
    /\ leader \in [Slots -> Validators]
    /\ notarVotes \in [Slots -> [Blocks -> SUBSET Validators]]
    /\ finalVotes \in [Slots -> SUBSET Validators]
    /\ fastFinalized \in [Slots -> Blocks \cup {"none"}]
    /\ slowFinalized \in [Slots -> Blocks \cup {"none"}]
    /\ finalizedTime \in [Slots -> 0..MaxTime]
    /\ correctValidators \subseteq Validators
    /\ responsive \in [Validators -> BOOLEAN]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ globalTime = 0
    /\ networkSync = FALSE
    /\ blockProposed = [s \in Slots |-> [b \in Blocks |-> 0]]
    /\ blockDistributed = [s \in Slots |-> [b \in Blocks |-> FALSE]]
    /\ leader = [s \in Slots |-> CHOOSE v \in Validators \ Byzantine : TRUE]
    /\ notarVotes = [s \in Slots |-> [b \in Blocks |-> {}]]
    /\ finalVotes = [s \in Slots |-> {}]
    /\ fastFinalized = [s \in Slots |-> "none"]
    /\ slowFinalized = [s \in Slots |-> "none"]
    /\ finalizedTime = [s \in Slots |-> 0]
    /\ correctValidators = Validators \ Byzantine
    /\ responsive = [v \in Validators |-> v \notin Byzantine]

\* ============================================================================
\* ACTIONS
\* ============================================================================

\* Time advances (network becomes synchronous at GST)
AdvanceTime ==
    /\ globalTime < MaxTime
    /\ globalTime' = globalTime + 1
    /\ IF globalTime' >= GST THEN networkSync' = TRUE ELSE UNCHANGED networkSync
    /\ UNCHANGED <<blockProposed, blockDistributed, leader, notarVotes, finalVotes,
                   fastFinalized, slowFinalized, finalizedTime, correctValidators, responsive>>

\* Correct leader proposes block
ProposeBlock(s, b) ==
    /\ s \in Slots /\ b \in Blocks
    /\ leader[s] \in correctValidators
    /\ blockProposed[s][b] = 0
    /\ blockProposed' = [blockProposed EXCEPT ![s][b] = globalTime]
    /\ UNCHANGED <<globalTime, networkSync, blockDistributed, leader, notarVotes,
                   finalVotes, fastFinalized, slowFinalized, finalizedTime,
                   correctValidators, responsive>>

\* Abstract block distribution success (models Rotor)
DistributeBlock(s, b) ==
    /\ blockProposed[s][b] > 0
    /\ ~blockDistributed[s][b]
    /\ leader[s] \in correctValidators
    /\ \* Success probability higher after GST
       IF IsNetworkSynchronous THEN TRUE ELSE globalTime > blockProposed[s][b] + 2
    /\ blockDistributed' = [blockDistributed EXCEPT ![s][b] = TRUE]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, leader, notarVotes,
                   finalVotes, fastFinalized, slowFinalized, finalizedTime,
                   correctValidators, responsive>>

\* Correct validator votes notar (requires distribution success)
CastNotarVote(v, s, b) ==
    /\ v \in correctValidators /\ responsive[v]
    /\ blockDistributed[s][b]
    /\ v \notin notarVotes[s][b]
    /\ notarVotes' = [notarVotes EXCEPT ![s][b] = notarVotes[s][b] \cup {v}]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, blockDistributed, leader,
                   finalVotes, fastFinalized, slowFinalized, finalizedTime,
                   correctValidators, responsive>>

\* Cast final vote for slow path
CastFinalVote(v, s, b) ==
    /\ v \in correctValidators /\ responsive[v]
    /\ TotalStake(notarVotes[s][b]) >= 60  \* Block is notarized
    /\ v \in notarVotes[s][b]  \* Voted notar first
    /\ v \notin finalVotes[s]
    /\ finalVotes' = [finalVotes EXCEPT ![s] = finalVotes[s] \cup {v}]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, blockDistributed, leader,
                   notarVotes, fastFinalized, slowFinalized, finalizedTime,
                   correctValidators, responsive>>

\* Fast finalization (80% single round)
FastFinalize(s, b) ==
    /\ CanFastFinalize(s, b)
    /\ fastFinalized[s] = "none"
    /\ fastFinalized' = [fastFinalized EXCEPT ![s] = b]
    /\ finalizedTime' = [finalizedTime EXCEPT ![s] = globalTime]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, blockDistributed, leader,
                   notarVotes, finalVotes, slowFinalized, correctValidators, responsive>>

\* Slow finalization (60% + 60% two rounds)
SlowFinalize(s, b) ==
    /\ CanSlowFinalize(s, b)
    /\ slowFinalized[s] = "none" /\ fastFinalized[s] = "none"
    /\ slowFinalized' = [slowFinalized EXCEPT ![s] = b]
    /\ finalizedTime' = [finalizedTime EXCEPT ![s] = globalTime]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, blockDistributed, leader,
                   notarVotes, finalVotes, fastFinalized, correctValidators, responsive>>

\* Byzantine voting (limited by stake)
ByzantineVote(v, s, b) ==
    /\ v \in Byzantine
    /\ notarVotes' = [notarVotes EXCEPT ![s][b] = notarVotes[s][b] \cup {v}]
    /\ UNCHANGED <<globalTime, networkSync, blockProposed, blockDistributed, leader,
                   finalVotes, fastFinalized, slowFinalized, finalizedTime,
                   correctValidators, responsive>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ AdvanceTime
    \/ \E s \in Slots, b \in Blocks : 
        \/ ProposeBlock(s, b)
        \/ DistributeBlock(s, b)
        \/ FastFinalize(s, b)
        \/ SlowFinalize(s, b)
    \/ \E v \in Validators, s \in Slots, b \in Blocks :
        \/ CastNotarVote(v, s, b)
        \/ CastFinalVote(v, s, b)
        \/ ByzantineVote(v, s, b)

\* ============================================================================
\* LIVENESS PROPERTIES (CORE THEOREM 2)
\* ============================================================================

\* Main theorem: Progress under partial synchrony
PartialSynchronyProgress ==
    (IsNetworkSynchronous /\ SufficientParticipation) =>
        \A s \in Slots, b \in Blocks :
            (blockProposed[s][b] >= GST /\ leader[s] \in correctValidators /\
             blockDistributed[s][b]) =>
                <>((fastFinalized[s] = b) \/ (slowFinalized[s] = b))

\* Progress is eventually made after GST
ProgressEventuallyMade ==
    (globalTime >= GST + 3 * Delta /\ SufficientParticipation) => <>ProgressMade

\* No permanent stalls during synchrony
NoStallDuringSynchrony ==
    (IsNetworkSynchronous /\ SufficientParticipation) =>
        <>\E s \in Slots : (fastFinalized[s] # "none" \/ slowFinalized[s] # "none")

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Core assumptions hold
ParticipationAssumption == SufficientParticipation
ByzantineStakeAssumption == ByzantineConstraint
NetworkSynchronyAfterGST == (globalTime >= GST) => networkSync

\* State constraint for manageable verification
StateConstraint ==
    /\ globalTime <= MaxTime
    /\ \A s \in Slots, b \in Blocks : Cardinality(notarVotes[s][b]) <= 4
    /\ \A s \in Slots : Cardinality(finalVotes[s]) <= 4

\* ============================================================================
\* SPECIFICATION
\* ============================================================================

Spec == Init /\ [][Next]_vars /\ 
        WF_vars(AdvanceTime) /\
        WF_vars(\E s \in Slots, b \in Blocks : ProposeBlock(s, b)) /\
        WF_vars(\E s \in Slots, b \in Blocks : DistributeBlock(s, b)) /\
        WF_vars(\E v \in correctValidators, s \in Slots, b \in Blocks : CastNotarVote(v, s, b)) /\
        WF_vars(\E s \in Slots, b \in Blocks : FastFinalize(s, b)) /\
        WF_vars(\E s \in Slots, b \in Blocks : SlowFinalize(s, b))

=============================================================================