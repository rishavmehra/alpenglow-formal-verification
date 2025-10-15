### Mathematics and Examples (Sections 1.2–1.5, 2.9–2.11)

**Overview**

The mathematics emphasizes stake-weighted thresholds for voting and certificates (80%, 60%, 40%, 20%), finalization time, and resilience assumptions.
The TLA+ specification implements these via `TotalStake` sums and conditions like:

* **SafeToNotarComplete**:
  `notar ≥ 40%` or `(notar + skip ≥ 60% and notar ≥ 20%)`
* **SafeToSkipComplete**:
  `skip + all_notar - max_notar ≥ 40%`

Certificate generation uses thresholds of 80% (fast-final), 60% (notar/skip/final/fallback).

### Configuration

* **Nodes**: 5 (v1–v5)
* **Slots**: 1–4
* **Window**: 4
* **ΔBlock**: 400 ms
* **ΔTimeout**: 600 ms

### Stakes

* v1 = 25
* v2 = 25
* v3 = 20
* v4 = 15
* v5 = 15 (Byzantine)
* **Total stake** = 100
* **Correct stake** (v1–v4) = 85 (>80%)
* **Byzantine stake** (v5) = 15 (<20%)

### Finalization Time

Defined as:

```
Finalization Time = min(δ80%, 2δ60%)
```

where `δθ` is the network delay for θ stake fraction to exchange messages (post-GST, partial synchrony).

Includes block/timeout delays:

* Window timeout = ΔTimeout + (slot offset × ΔBlock)
* Example: for slot 4 → 600 + (3 × 400) = 1800 ms

### Resilience Assumptions

* **Assumption 1 (safety/liveness)**: Byzantine <20% (v5=15), correct >80% (85)
* **Assumption 2 (crashes with stronger network)**: Byzantine <20%, crashes ≤20%, correct >60%

### Theorems

* **Safety (Theorem 1)**: No conflicting finals. If a correct node finalizes block `b` in slot `s`, then any future finalized block `b'` in slot `s' ≥ s` descends from `b`. Ensured by vote uniqueness and non-equivocation.

* **Liveness (Theorem 2)**: Post-GST, with a correct leader and Rotor success, window blocks finalize (progress guaranteed if >60% honest).

Supporting lemmas use stake math for uniqueness and certificate conditions.

### Example Calculations (Updated Stakes)

### Definitions

* `TotalStake(S)`: sum of stakes in set S

  * Example: TotalStake({v1,v2,v3}) = 70
* `SafeToNotarComplete(n, s, b)`:
  `notar_b ≥ 40` or `(notar_b + skip_s ≥ 60 and notar_b ≥ 20)`
* `SafeToSkipComplete(n, s)`:
  `skip_s + sum(all_notar) - max_notar ≥ 40`

### Example 1: Fast-Final Path

* All correct (v1–v4) notarize block b1 = 85
* v5 votes skip (15)

Check: `notar_b1 = 85 ≥ 80` → fast-final certificate

If `δ80% = 500 ms` and `δ60% = 300 ms`:

```
Finalization Time = min(500, 2×300) = min(500, 600) = 500 ms
```

### Example 2: SafeToNotar

* v1,v2 notarize b1 (50)
* v3 skip (20)
* v4 notarize b2 (15)
* v5 notarize b1 (malicious +15) → notar_b1 = 65

Conditions:

* `65 ≥ 40` → true
* `(notar + skip = 85 ≥ 60 and notar = 65 ≥ 20)` → true

→ Notarization certificate if stake ≥60 (yes).

If v5 crashes: notar_b1 = 50 (<60), but safe if total ≥60:

* `50 + 20 = 70 ≥ 60 and 50 ≥ 20` → true

### Example 3: SafeToSkip

* v3,v4 skip = 35
* v1,v2 notarize across blocks = 50 (max_notar = 25 for one block)
* v5 skip (+15) = 50 total skip

Check: `50 + 50 - 25 = 75 ≥ 40` → safe condition met

* Skip total = 50 (<60), but combined condition allows fallback if ≥60 overall

If v5 crashes: skip = 35, calculation → `35 + 50 - 25 = 60 ≥ 40` → safe

### Example 4: Finalization with Timeout

* Slot 1 timeout = 600 ms
* Slot 3 window timeout = 600 + (2 × 400) = 1400 ms
* If v1–v3 vote final (25 + 25 + 20 = 70 ≥ 60) → final certificate

**Resilience test**:

* Byzantine v5 = 15 (<20%), satisfies Assumption 1
* Correct stake = 85 (>60%) → liveness holds
* Under Assumption 2: tolerate v4 crash (15%), correct = 70 (>60%) → still valid