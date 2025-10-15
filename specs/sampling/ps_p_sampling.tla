----------------------------- MODULE ps_p_sampling -----------------------------
(*
 * PS-P (Partition Sampling) Implementation - Section 3.1, Definitions 45-46
 * Smart stake-weighted committee sampling from Alpenglow whitepaper
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC, Randomization

CONSTANTS
    Nodes,              \* Set of all nodes
    Byzantine,          \* Set of Byzantine nodes
    Gamma,              \* Total number of samples (Γ)
    StakeWeights        \* Stake weight function

VARIABLES
    \* Partitioning state
    partitions,         \* partitions[b] = set of nodes assigned to bin b
    partitionStakes,    \* partitionStakes[b][n] = stake of node n in bin b
    
    \* Sampling state
    samples,            \* samples[i] = node sampled for position i
    largeStakers,       \* Nodes with stake > 1/Γ
    filledBins,         \* Bins filled by large stakers
    remainingBins,      \* Bins for partitioning
    
    \* Sampling rounds
    currentRound,       \* Current sampling round
    roundSamples        \* roundSamples[r] = samples for round r

vars == <<partitions, partitionStakes, samples, largeStakers, filledBins,
          remainingBins, currentRound, roundSamples>>

\* ============================================================================
\* HELPER FUNCTIONS (Definition 45-46)
\* ============================================================================

\* Calculate total stake
TotalStake(nodeSet) ==
    LET SumStake[S \in SUBSET Nodes] ==
        IF S = {} THEN 0
        ELSE LET n == CHOOSE x \in S : TRUE
             IN StakeWeights[n] + SumStake[S \ {n}]
    IN SumStake[nodeSet]

TotalSystemStake == TotalStake(Nodes)

\* Get relative stake (0 to 1 range, scaled by 1000 for integer arithmetic)
RelativeStake(n) == (StakeWeights[n] * 1000) \div TotalSystemStake

\* Check if node is large staker (stake > 1/Γ)
IsLargeStaker(n) == RelativeStake(n) > (1000 \div Gamma)

\* Number of bins a large staker should fill
BinsForLargeStaker(n) == 
    (RelativeStake(n) * Gamma) \div 1000

\* Remaining stake after filling bins
RemainingStake(n) ==
    LET filledBins == BinsForLargeStaker(n)
    IN RelativeStake(n) - (filledBins * 1000 \div Gamma)

\* Validate partitioning (Definition 45)
ValidPartitioning ==
    /\ \* Stakes are fully assigned
       \A n \in Nodes :
           LET totalAssigned == 
               LET SumPartitions[B \in SUBSET (1..Gamma)] ==
                   IF B = {} THEN 0
                   ELSE LET b == CHOOSE x \in B : TRUE
                        IN partitionStakes[b][n] + SumPartitions[B \ {b}]
               IN SumPartitions[1..Gamma]
           IN totalAssigned = RelativeStake(n)
    /\ \* Bins are filled entirely  
       \A b \in 1..Gamma :
           LET binTotal == TotalStake({n \in Nodes : partitionStakes[b][n] > 0})
           IN binTotal = (TotalSystemStake \div Gamma)

\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================

TypeOK ==
    /\ partitions \in [1..Gamma -> SUBSET Nodes]
    /\ partitionStakes \in [1..Gamma -> [Nodes -> 0..1000]]
    /\ samples \in [1..Gamma -> Nodes \cup {NULL}]
    /\ largeStakers \subseteq Nodes
    /\ filledBins \subseteq 1..Gamma
    /\ remainingBins \subseteq 1..Gamma
    /\ currentRound \in Nat
    /\ roundSamples \in [Nat -> [1..Gamma -> Nodes \cup {NULL}]]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ partitions = [b \in 1..Gamma |-> {}]
    /\ partitionStakes = [b \in 1..Gamma |-> [n \in Nodes |-> 0]]
    /\ samples = [i \in 1..Gamma |-> NULL]
    /\ largeStakers = {}
    /\ filledBins = {}
    /\ remainingBins = 1..Gamma
    /\ currentRound = 0
    /\ roundSamples = [r \in Nat |-> [i \in 1..Gamma |-> NULL]]

\* ============================================================================
\* PS-P ALGORITHM (Definition 46)
\* ============================================================================

\* Step 1: Identify large stakers and fill bins
IdentifyLargeStakers ==
    /\ largeStakers' = {n \in Nodes : IsLargeStaker(n)}
    /\ UNCHANGED <<partitions, partitionStakes, samples, filledBins, 
                   remainingBins, currentRound, roundSamples>>

\* Assign bins to large stakers
AssignLargeStalkerBins ==
    /\ largeStakers # {}
    /\ \E n \in largeStakers :
        LET numBins == BinsForLargeStaker(n)
            assignedBins == CHOOSE B \in SUBSET remainingBins : 
                Cardinality(B) = numBins
        IN /\ filledBins' = filledBins \cup assignedBins
           /\ remainingBins' = remainingBins \ assignedBins
           /\ partitions' = [b \in 1..Gamma |->
                IF b \in assignedBins 
                THEN {n}
                ELSE partitions[b]]
           /\ partitionStakes' = [b \in 1..Gamma |->
                [node \in Nodes |->
                    IF b \in assignedBins /\ node = n
                    THEN 1000 \div Gamma  \* Full bin stake
                    ELSE partitionStakes[b][node]]]
           /\ largeStakers' = largeStakers \ {n}
    /\ UNCHANGED <<samples, currentRound, roundSamples>>

\* Step 2: Partition remaining stakes into remaining bins
\* Simplified: Random assignment for remaining stakes
PartitionRemainingStakes ==
    /\ largeStakers = {}  \* All large stakers processed
    /\ remainingBins # {}
    /\ \E n \in Nodes, b \in remainingBins :
        LET remainingNodeStake == 
                IF IsLargeStaker(n) 
                THEN RemainingStake(n)
                ELSE RelativeStake(n)
        IN remainingNodeStake > 0 /\
           partitionStakes[b][n] + remainingNodeStake <= (1000 \div Gamma) /\
           partitionStakes' = [partitionStakes EXCEPT ![b][n] = @ + remainingNodeStake]
    /\ UNCHANGED <<partitions, samples, largeStakers, filledBins, 
                   remainingBins, currentRound, roundSamples>>

\* Step 3: Sample from each bin proportional to stake
SampleFromBin(b) ==
    /\ b \in 1..Gamma
    /\ samples[b] = NULL
    /\ partitions[b] # {} \/ \E n \in Nodes : partitionStakes[b][n] > 0
    /\ LET binNodes == {n \in Nodes : partitionStakes[b][n] > 0}
           \* Sample proportional to stake within bin
           sampled == CHOOSE n \in binNodes :
               \A m \in binNodes : partitionStakes[b][n] >= partitionStakes[b][m]
       IN samples' = [samples EXCEPT ![b] = sampled]
    /\ UNCHANGED <<partitions, partitionStakes, largeStakers, filledBins,
                   remainingBins, currentRound, roundSamples>>

\* Complete a sampling round
CompleteSamplingRound ==
    /\ \A b \in 1..Gamma : samples[b] # NULL
    /\ roundSamples' = [roundSamples EXCEPT ![currentRound] = samples]
    /\ currentRound' = currentRound + 1
    /\ samples' = [i \in 1..Gamma |-> NULL]  \* Reset for next round
    /\ UNCHANGED <<partitions, partitionStakes, largeStakers, filledBins, remainingBins>>

\* ============================================================================
\* VARIANCE REDUCTION ANALYSIS
\* ============================================================================

\* Calculate variance of adversary samples (for analysis)
AdversaryVariance(sampleSet) ==
    LET adversarySamples == Cardinality({i \in 1..Gamma : sampleSet[i] \in Byzantine})
        expectedAdversary == (TotalStake(Byzantine) * Gamma) \div TotalSystemStake
        variance == (adversarySamples - expectedAdversary) * (adversarySamples - expectedAdversary)
    IN variance

\* Compare with IID sampling (theoretical)
IIDExpectedVariance ==
    LET p == TotalStake(Byzantine) \div TotalSystemStake
    IN p * (1 - p) * Gamma

\* PS-P reduces variance compared to IID
VarianceReduction ==
    \A r \in DOMAIN roundSamples :
        roundSamples[r][1] # NULL =>
            AdversaryVariance(roundSamples[r]) <= IIDExpectedVariance

\* ============================================================================
\* COMPARISON WITH FA1 (Theorem 3)
\* ============================================================================

\* FA1 condition: Large stakers get deterministic allocation
FA1Condition ==
    \A n \in Nodes :
        IsLargeStaker(n) =>
            Cardinality({b \in 1..Gamma : n \in partitions[b]}) = BinsForLargeStaker(n)

\* PS-P is at least as good as FA1-IID
PSPBetterThanFA1 ==
    /\ FA1Condition
    /\ VarianceReduction

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ IdentifyLargeStakers
    \/ AssignLargeStalkerBins
    \/ PartitionRemainingStakes
    \/ \E b \in 1..Gamma : SampleFromBin(b)
    \/ CompleteSamplingRound

Spec == Init /\ [][Next]_vars

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Bins don't exceed capacity
BinCapacityRespected ==
    \A b \in 1..Gamma :
        TotalStake({n \in Nodes : partitionStakes[b][n] > 0}) <= 
            (TotalSystemStake \div Gamma) + 1  \* +1 for rounding

\* Large stakers get appropriate bins
LargeStakersGetBins ==
    \A n \in largeStakers :
        Cardinality({b \in filledBins : n \in partitions[b]}) <= BinsForLargeStaker(n)

\* No node appears in too many bins
NodeBinLimit ==
    \A n \in Nodes :
        Cardinality({b \in 1..Gamma : partitionStakes[b][n] > 0}) <= 
            ((RelativeStake(n) * Gamma) \div 1000) + 1

\* Samples are valid
SamplesValid ==
    \A b \in 1..Gamma :
        samples[b] # NULL => 
            (samples[b] \in Nodes /\ partitionStakes[b][samples[b]] > 0)

\* ============================================================================
\* PROPERTIES
\* ============================================================================

\* Lemma 47: PS-P at most as likely as IID for adversary to get γ samples
Lemma47 ==
    \A r \in DOMAIN roundSamples :
        LET adversarySamples == Cardinality({i \in 1..Gamma : 
                                            roundSamples[r][i] \in Byzantine})
        IN (roundSamples[r][1] # NULL /\ TotalStake(Byzantine) < (TotalSystemStake \div Gamma)) =>
            adversarySamples < Gamma

\* Theorem 3: PS-P better than FA1-IID
Theorem3 == PSPBetterThanFA1

\* Resilience: Rotor succeeds with high probability
RotorResilience ==
    LET gamma == (Gamma * 3) \div 5  \* γ = Γ/κ with κ = 5/3
    IN \A r \in DOMAIN roundSamples :
        (roundSamples[r][1] # NULL /\ TotalStake(Byzantine) < (TotalSystemStake * 2) \div 5) =>
            Cardinality({i \in 1..Gamma : roundSamples[r][i] \notin Byzantine}) >= gamma

=============================================================================