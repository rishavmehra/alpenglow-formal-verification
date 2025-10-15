# Mathematical Analysis of Alpenglow Protocol with Examples

## 1. Core Data Structures

### 1.1 Shreds, Slices, and Blocks (Definitions 1-4)

**Whitepaper Definition:**
- A shred is an erasure-coded fragment: `(s, t, i, zt, rt, (di, πi), σt)`
- A slice is reconstructed from γ shreds: `(s, t, zt, rt, Mt, σt)`
- A block is a sequence of slices: `b = {(s, t, zt, rt, Mt, σt)}t∈{1,...,k}`

**Example:**
Consider a block in slot 3 with 2 slices, where each slice is encoded into 6 shreds, and we need at least 3 shreds to reconstruct a slice (γ=3, Γ=6):

```
Shred Example: (3, 1, 2, 0, "merkleRoot123", ("shredData2", ["path2"]), "sig123")
- Slot 3, Slice 1, Shred index 2, Not last slice (zt=0)
- With Merkle root "merkleRoot123" and leader signature "sig123"

Complete Block (after reconstruction):
b = {(3, 1, 0, "merkleRoot123", "sliceData1", "sig123"),
     (3, 2, 1, "merkleRoot456", "sliceData2", "sig456")}
```

**TLA+ Implementation:**
```tla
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
```

## 2. Rotor Protocol

### 2.1 Erasure Coding (Section 1.6)

**Whitepaper Description:**
For integer parameters Γ ≥ γ ≥ 1, a (Γ, γ) Reed-Solomon erasure code encodes a payload M as Γ pieces where any γ pieces are enough to reconstruct M.

**Example:**
For γ=3, Γ=6:
- Original data: 300 bytes
- Encoded into 6 shreds of ~100 bytes each
- Any 3 shreds allow reconstruction
- Data expansion ratio κ = Γ/γ = 6/3 = 2

**TLA+ Implementation:**
```tla
CanReconstructSlice(shredSet, slotNum, sliceNum) ==
    LET relevantShreds == {s ∈ shredSet : s.slot = slotNum ∧ s.slice = sliceNum}
    IN Cardinality(relevantShreds) >= Gamma
```

### 2.2 PS-P Sampling Algorithm (Section 3.1)

**Whitepaper Description (Definition 46):**
PS-P sampling has 3 steps:
1. For nodes with relative stake ρᵢ > 1/Γ, fill ⌊ρᵢΓ⌋ bins with node i
2. Calculate remaining stake ρ'ᵢ = ρᵢ - ⌊ρᵢΓ⌋/Γ
3. Partition remaining stakes into the remaining bins

**Example:**
Assume 4 nodes with stakes:
- Node A: 40%
- Node B: 30% 
- Node C: 20%
- Node D: 10%

With Γ=10:
- Step 1: Node A gets ⌊0.4×10⌋ = 4 bins, remaining stake ρ'ₐ = 0.4 - 4/10 = 0
- Step 1: Node B gets ⌊0.3×10⌋ = 3 bins, remaining stake ρ'ᵦ = 0.3 - 3/10 = 0
- Step 1: Node C gets ⌊0.2×10⌋ = 2 bins, remaining stake ρ'ᵧ = 0.2 - 2/10 = 0
- Step 1: Node D gets ⌊0.1×10⌋ = 1 bin, remaining stake ρ'ᵈ = 0.1 - 1/10 = 0
- Step 2/3: No remaining bins or stake to distribute
- Final allocation: [A,A,A,A,B,B,B,C,C,D]

**TLA+ Implementation (Simplified):**
```tla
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
    IN 
        [i ∈ 1..numShreds |-> /* assignment of node to bin i */]
```

## 3. Resilience Properties

### 3.1 Rotor Resilience (Lemma 7)

**Whitepaper Statement:**
"Assume the leader is correct, and erasure coding over-provisioning is at least κ = Γ/γ > 5/3. If γ → ∞, with probability 1, a slice is received correctly."

**Example:**
With γ=30, Γ=60 (κ=2):
- Byzantine nodes control <20% stake
- Expected value of correct relays is 60% × 60 = 36 > γ
- By Chernoff bound, probability approaches 1 that at least γ=30 shreds will arrive correctly

**TLA+ Implementation:**
```tla
RotorResilienceEnhanced ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        ExpansionRatio * 3 > 5 /\  \* κ > 5/3 condition from Lemma 7
        ByzantineStake < 20) =>
       <>(\A s \in (0..MaxSlots) : 
           slices[s][1] # "EMPTY" => 
           \E n \in CorrectNodes : s \in reconstructedBlocks[n]))
```

### 3.2 20+20 Resilience (Section 2.11)

**Whitepaper Description:**
Alpenglow can tolerate:
- Byzantine nodes controlling <20% of stake (Assumption 1) 
- An additional 20% of stake being offline/crashed under good network conditions (Assumption 2)

**Example:**
With 100 nodes of equal stake:
- 20 nodes are Byzantine
- 20 nodes are crashed
- 60 nodes are correct
- With κ=2 and Γ=60, a majority of correct nodes (>30) can still reconstruct blocks

**TLA+ Implementation:**
```tla
Crashed ==
    IF ResilienceScenario = "Byzantine20Crash20" THEN 
         LET crashedCount == Cardinality(Nodes) \div 5 \* 20% crashed
             /* ... */
         IN {n \in Nodes : /* nodes in crashed set */}
    /* other scenarios */

ByzantineResilience == ByzantineStake < 20
CrashResilience == ByzantineStake < 20 /\ (ByzantineStake + CrashedStake) < 40
```

## 4. Latency Properties

### 4.1 Rotor Latency (Lemma 8)

**Whitepaper Statement:**
"If Rotor succeeds, network latency of Rotor is at most 2δ. A high over-provisioning factor κ can reduce latency. In the extreme case with n → ∞ and κ → ∞, we can bring network latency down to δ."

**Example:**
With average network delay δ = 80ms:
- Leader sends shreds to relays: δ = 80ms
- Relays forward to nodes: δ = 80ms
- Total latency: 2δ = 160ms
- With high κ, relays on direct path reduce latency toward δ = 80ms

**TLA+ Implementation:**
```tla
RotorLatencyEnhanded ==
    [](((\A s \in (0..MaxSlots) : leader[s] \notin (Byzantine \union Crashed)) /\
        timeStep > 2 * NetworkDelayModel.delta80 /\
        ~networkPartitioned) =>
       \A n1, n2 \in CorrectNodes, s \in (0..MaxSlots) :
         (s \in reconstructedBlocks[n1] /\ s \in reconstructedBlocks[n2]) =>
         recTimes[n2][s] - recTimes[n1][s] <= 2 * NetworkDelayModel.delta80)
```

### 4.2 min(δ80%, 2δ60%) Property (Section 1.3)

**Whitepaper Statement:**
"Alpenglow achieves the fastest possible consensus. In particular, after a block is distributed, our protocol finalizes the block in min(δ80%, 2δ60%) time."

**Example:**
Assuming:
- δ80% = 150ms (time to reach 80% stake nodes)
- δ60% = 70ms (time to reach 60% stake nodes in a low-latency cluster)

Then:
- min(δ80%, 2δ60%) = min(150ms, 140ms) = 140ms
- Block finalization takes 140ms after distribution
- Second round voting path is faster in this case

**TLA+ Implementation:**
```tla
LatencyProperty ==
    []((/* conditions */) =>
       \A s \in (0..MaxSlots) :
         stakeReached[s].pct80 # -1 /\ stakeReached[s].pct60 # -1 =>
         LET delta80 == stakeReached[s].pct80
             delta60_doubled == stakeReached[s].pct60 * 2
             expected_finalization == IF delta80 <= delta60_doubled 
                                     THEN delta80 
                                     ELSE delta60_doubled
         IN /* check that actual time matches expected */
```

## 5. Bandwidth Optimality

### 5.1 Bandwidth Analysis (Lemma 9)

**Whitepaper Statement:**
"Assume a fixed leader sending data at rate βℓ ≤ β̄. Then, at every correct node, Rotor delivers block data at rate βℓ/κ in expectation. Up to the data expansion rate κ = Γ/γ, this is optimal."

**Example:**
Assume:
- Leader bandwidth βℓ = 1 Gbps
- κ = 2 (Γ=60, γ=30)
- 100 nodes with stake proportional to bandwidth

Then:
- Each node receives data at rate βℓ/κ = 500 Mbps
- Each relay forwards to n-2 nodes at rate proportional to stake
- A node with 5% stake uses 50 Mbps of outgoing bandwidth
- Total available bandwidth is utilized optimally

**TLA+ Implementation:**
```tla
BandwidthOptimality ==
    [](timeStep > 20 =>
       \A n1, n2 \in CorrectNodes :
         (Stake[n1] > 0 /\ Stake[n2] > 0 /\ bandwidth[n2] > 0) =>
         bandwidth[n1] * Stake[n2] <= 
         (DataExpansionRate + 1) * bandwidth[n2] * Stake[n1])
```

## 6. Practical Parameter Calculations

### 6.1 Recommended Parameter Settings (Section 3.5)

**Whitepaper Values:**
- Blocks per leader window w = 4
- Data shreds per slice γ = 32
- Coding shreds per slice Γ = 64
- Data expansion ratio κ = 2
- Block time ∆block = 400 ms

**Example Calculation:**
For a typical 256KB block:
- Encoded into Γ=64 shreds of 4KB each
- Need γ=32 shreds to reconstruct
- With 1,500 nodes and κ=2:
  * Leader sends 64 shreds at 256KB
  * Each relay sends to ~1,498 nodes, proportional to stake
  * Node with 1% stake forwards ~15 shreds
  * Total bandwidth: 32.27 Mbit/s per node

**TLA+ Implementation Parameters:**
```tla
CONSTANTS 
    Gamma = 3,              \* Simplified from 32 for model checking
    TotalShreds = 6,        \* Simplified from 64 for model checking
    ExpansionRatio == TotalShreds \div Gamma  \* κ = 2
```