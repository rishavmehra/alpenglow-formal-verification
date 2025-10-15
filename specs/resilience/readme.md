# Alpenglow Resilience Mathematical Analysis

### ASSUMPTION 1 (Byzantine Tolerance - Section 1.2)

**Mathematical Formulation:**
- Byzantine nodes control stake fraction f where 5f < 1 (i.e., f < 20%)
- In TLA+: `A1 == 5 * ByzStake < TotalStake`

**Calculation Example:**
- With Byzantine stake = 15 units, Total stake = 85 units
- Byzantine percentage = 15/85 = 17.65%
- Check 5f < 1: 5 * 0.1765 = 0.8825 < 1 ✓
- In TLA+: 5 * 15 = 75, which is < 85 ✓

### ASSUMPTION 2 (20+20 Resilience - Section 2.11)

**Mathematical Formulation:**
- Byzantine stake fraction f < 20%
- Crashed stake fraction c < 20%
- Correct stake fraction > 60%
- In TLA+: `A2 == /\ 5 * ByzStake < TotalStake /\ 5 * CrashStake < TotalStake /\ 5 * CorrectStake > 3 * TotalStake`

**Calculation Example:**
- Byzantine stake = 15 units (17.65%)
- Max crashed stake = 15 units (17.65%)
- Correct stake = 55 units (64.7%)
- Check f < 20%: 17.65% < 20% ✓
- Check c < 20%: 17.65% < 20% ✓
- Check correct > 60%: 64.7% > 60% ✓

### ASSUMPTION 3 (Rotor Non-Equivocation - Section 2.11)

**Mathematical Formulation:**
- If two correct nodes receive blocks in the same slot, they receive the same block
- In TLA+: 
  ```
  A3 == \A s \in 1..MaxSlots, n1, n2 \in Nodes \ Byzantine :
    ~crashed[n1] /\ ~crashed[n2] /\
    blockDistributed[n1][s] # NoBlock /\ 
    blockDistributed[n2][s] # NoBlock =>
      blockDistributed[n1][s] = blockDistributed[n2][s]
  ```

### RESILIENCE2020 (Combined Property)

**Mathematical Formulation:**
- Combines A1 and A2 into a single property
- In TLA+: `Resilience2020 == A1 /\ A2`

### NETWORK CALCULATION (Section 2.11)

**Mathematical Formulation:**
- After GST, network is synchronous with bounded message delay
- In TLA+: `MaxDelay == IF IsAfterGST THEN 1 ELSE 5`
- Dual-path consensus validation:
  - Fast path (80% stake): 1δ latency
  - Slow path (60% stake): 2δ latency
  - Combined latency: min(δ₈₀%, 2δ₆₀%)

**Voting Thresholds Calculation:**
- Fast-finalization (80% threshold):
  - In TLA+: `Sum(notarVotes[slotId][blockId]) * 5 > 4 * TotalStake`
  - Example: 80% of 85 = 68 stake
  - Check: 68 * 5 > 4 * 85 ⟹ 340 > 340 ✓

- Notarization (60% threshold):
  - In TLA+: `Sum(notarVotes[slotId][blockId]) * 5 >= 3 * TotalStake`
  - Example: 60% of 85 = 51 stake
  - Check: 51 * 5 >= 3 * 85 ⟹ 255 >= 255 ✓

### TLA+ CONSTRAINTS CALCULATION

**StateConstraint (State Space Limitation):**
```
StateConstraint ==
  /\ globalTime <= 7
  /\ slot <= 2
  /\ Cardinality({n \in Nodes : crashed[n] /\ ~(n \in Crashed)}) <= 1
```

**StrongConstraint (Progress Forcing):**
```
StrongConstraint == 
  \/ slot > 1
  \/ (\E n \in Nodes \ Byzantine: blockDistributed[n][1] # NoBlock)
  \/ globalTime < 3
```
