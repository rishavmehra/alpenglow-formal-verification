# Mathematical Analysis of Timeout

## 1. Timeout Calculation (Definition 17)

### Whitepaper Definition
From the whitepaper's Definition 17:
> When a node v's Pool emits the first event ParentReady(s, ...), Timeout(i) events for the leader window beginning with s (for all i ∈ windowSlots(s)) are scheduled at the following times:
>
> Timeout(i) : clock() + Δ_timeout + (i - s + 1) · Δ_block

### TLA+ Implementation
In timeout_skip.tla, the timeout calculation is implemented as:
```tla
CalculateTimeout(s, i) ==
    globalTime + DeltaTimeout + (i - s + 1) * DeltaBlock
```

And timeouts are set for the entire window in the EmitParentReady action:
```tla
EmitParentReady(v, s) ==
    ...
    /\ LET newTimeouts == [slot \in Slots |->
                             IF slot \in windowSlots[s] 
                             THEN CalculateTimeout(s, slot)
                             ELSE timeouts[v][slot]]
       IN timeouts' = [timeouts EXCEPT ![v] = newTimeouts]
    ...
```

### Mathematical Proof of Alignment
Let's prove these are equivalent:

1. The formula structure is identical: clock() + Δ_timeout + (i - s + 1) · Δ_block ≡ globalTime + DeltaTimeout + (i - s + 1) * DeltaBlock
2. Both apply the formula to all slots in the window: ∀i ∈ windowSlots(s)
3. Both set timeouts only when ParentReady is emitted for the first slot of a window

### Example Calculation
With parameters DeltaTimeout = 3, DeltaBlock = 2, and current globalTime = 10:
- For a window starting at slot s = 5 with 4 slots:
  - Timeout(5) = 10 + 3 + (5-5+1)*2 = 10 + 3 + 2 = 15
  - Timeout(6) = 10 + 3 + (6-5+1)*2 = 10 + 3 + 4 = 17
  - Timeout(7) = 10 + 3 + (7-5+1)*2 = 10 + 3 + 6 = 19
  - Timeout(8) = 10 + 3 + (8-5+1)*2 = 10 + 3 + 8 = 21

## 2. SafeToSkip Condition (Definition 16)

### Whitepaper Definition
From Definition 16:
> SafeToSkip(s): The event is only issued if the node voted in slot s already, but not to skip s. Moreover:
> 
> skip(s) + ∑_b notar(b) - max_b notar(b) ≥ 40%

Where:
- skip(s) is the cumulative stake of nodes whose skip votes for slot s are in Pool
- ∑_b notar(b) is the total stake that voted to notarize any block
- max_b notar(b) is the maximum stake that voted to notarize a specific block

### TLA+ Implementation
In timeout_skip.tla, this is implemented as:
```tla
SafeToSkipCondition(s) ==
    LET skipStake == TotalStake(SkipVoters(s))
        totalNotarStake == TotalNotarStake(s)
        maxNotarStake == MaxNotarStakeInSlot(s)
    IN skipStake + totalNotarStake - maxNotarStake >= 40
```

### Mathematical Proof of Alignment
Let's prove these are equivalent:

1. skipStake corresponds to skip(s): It's the cumulative stake of all nodes that voted skip
2. totalNotarStake corresponds to ∑_b notar(b): It's the cumulative stake across all notarization votes
3. maxNotarStake corresponds to max_b notar(b): It's the maximum stake for any single block
4. The formula structure is identical: skip(s) + ∑_b notar(b) - max_b notar(b) ≥ 40% ≡ skipStake + totalNotarStake - maxNotarStake >= 40

### Example Calculation
Consider this scenario:
- Block b1 has notarization votes from v1 and v2 (stake 30 + 30 = 60%)
- Block b2 has notarization votes from v3 (stake 25%)
- v4 (stake 15%) voted to skip slot s

The SafeToSkip calculation would be:
- skipStake = 15% (from v4)
- totalNotarStake = 60% + 25% = 85% (all notarization votes)
- maxNotarStake = 60% (maximum for any single block, which is b1)
- skipStake + totalNotarStake - maxNotarStake = 15% + 85% - 60% = 40%

Since this equals 40%, the SafeToSkip condition is met.

## 3. trySkipWindow Implementation (Algorithm 2)

### Whitepaper Algorithm
From Algorithm 2:
```
function trySkipWindow(s)
   for k ∈ windowSlots(s) do   // skip unvoted slots
      if Voted ∉ state[k] then
         broadcast SkipVote(k)  // skip vote
         state[k] ← state[k] ∪ {Voted, BadWindow}
         pendingBlocks[k] ← ⊥   // won't vote notar after skip
```

### TLA+ Implementation
In timeout_skip.tla, this is implemented as:
```tla
TimeoutOccurs(v, s) ==
    ...
    /\ LET unvotedSlots == {slot \in windowSlots[s] : ~voted[v][slot]}
          newSkipVotes == [slot \in Slots |->
                             IF slot \in unvotedSlots 
                             THEN TRUE
                             ELSE skipVotes[v][slot]]
          newVoted == [slot \in Slots |->
                         IF slot \in unvotedSlots 
                         THEN TRUE
                         ELSE voted[v][slot]]
       IN /\ skipVotes' = [skipVotes EXCEPT ![v] = newSkipVotes]
          /\ voted' = [voted EXCEPT ![v] = newVoted]
    ...
```
