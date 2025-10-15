## Mathematical Analysis for Safety Properties

### 1. No Two Conflicting Blocks Can Be Finalized in the Same Slot

**Mathematical Foundation:**
```
∀s ∈ Slots, ∀v₁, v₂ ∈ Correct, ∀b₁, b₂ ∈ Blocks:
(finalized[v₁][s] = b₁ ∧ finalized[v₂][s] = b₂ ∧ b₁ ≠ "none" ∧ b₂ ≠ "none") ⟹ b₁ = b₂
```

**Example with your configuration:**
- Validators = {v1, v2, v3, v4}, Byzantine = {v4}
- Slot s = 1, Blocks = {b1, genesis}
- If v1 finalizes b1 in slot 1 and v2 finalizes genesis in slot 1 → **VIOLATION**
- If v1 finalizes b1 in slot 1 and v2 finalizes b1 in slot 1 → **VALID**

**TLA+ Verification:**
```tla
SingleSlotFinalizationSafety ==
    \A v1, v2 \in Validators \ Byzantine : \A s \in Slots : \A b1, b2 \in Blocks :
        (nodeFinalized[v1][s] = b1 /\ nodeFinalized[v2][s] = b2 /\
         b1 # "none" /\ b2 # "none") => b1 = b2
```
**Status: ✅ CORRECT** - Properly models single finalization per slot across all correct validators.

---

### 2. Chain Consistency Under 20% Byzantine Stake

**Mathematical Foundation (Theorem 1):**
```
Byzantine_stake < 20% ∧ 
∀v₁, v₂ ∈ Correct, ∀s₁, s₂ ∈ Slots, ∀b₁, b₂ ∈ Blocks:
(s₁ ≤ s₂ ∧ finalized[v₁][s₁] = b₁ ∧ finalized[v₂][s₂] = b₂) ⟹ IsAncestor(b₁, b₂)
```

**Byzantine Stake Calculation:**
- Total stake = 50 + 35 + 15 + 15 = 115
- Byzantine stake (v4) = 15
- Byzantine percentage = (15/115) × 100 = **13.04% < 20%** ✅

**Example Chain Consistency:**
```
Slot 1: v1 finalizes genesis
Slot 2: v2 finalizes b1 (parent = genesis)
Slot 3: v3 finalizes b2 (parent = b1)

Chain: genesis → b1 → b2
∀ pairs: IsAncestor(genesis, b1) = TRUE ✅
          IsAncestor(genesis, b2) = TRUE ✅  
          IsAncestor(b1, b2) = TRUE ✅
```

**TLA+ Verification:**
```tla
ChainConsistencyByzantine ==
    /\ ByzantineStakeOK  \* 13% < 20% ✅
    /\ \A v1, v2 \in Validators \ Byzantine : \A s1, s2 \in Slots : \A b1, b2 \in Blocks :
        (s1 <= s2 /\ nodeFinalized[v1][s1] = b1 /\ nodeFinalized[v2][s2] = b2 /\
         b1 # "none" /\ b2 # "none") => IsAncestor(b1, b2)
```
**Status: ✅ CORRECT** - Implements Theorem 1 exactly as stated in whitepaper.

---

### 3. Certificate Uniqueness and Non-Equivocation  

**Mathematical Foundation:**
```
∀s ∈ Slots: |{b ∈ Blocks : FastFinalCert[s][b] = TRUE}| ≤ 1
∀s ∈ Slots: |{b ∈ Blocks : NotarCert[s][b] = TRUE}| ≤ 1  
∀s ∈ Slots: SkipCert[s] = TRUE ⟹ ¬∃b: NotarCert[s][b] = TRUE
```

**Example Certificate Thresholds:**
```
Fast-finalization: ≥80% stake = ≥92 stake units
- v1 + v2 + v3 = 50 + 35 + 15 = 100 ≥ 92 ✅ (can create cert)
- v1 + v2 = 50 + 35 = 85 < 92 ❌ (cannot create cert)

Notarization: ≥60% stake = ≥69 stake units  
- v1 + v2 = 50 + 35 = 85 ≥ 69 ✅ (can create cert)
- v1 + v3 = 50 + 15 = 65 < 69 ❌ (cannot create cert)
```

**Non-Equivocation Example:**
```
Slot 1: If FastFinalCert[1][b1] = TRUE
       Then FastFinalCert[1][genesis] = FALSE (uniqueness)
       And SkipCert[1] = FALSE (exclusion)
```

**TLA+ Verification:**
```tla
CertificateUniquenessComplete ==
    /\ \A s \in Slots : Cardinality({b \in validBlocks : fastFinalCerts[s][b]}) <= 1
    /\ \A s \in Slots : Cardinality({b \in validBlocks : notarCerts[s][b]}) <= 1  
    /\ \A s \in Slots : skipCerts[s] => 
           (~finalCerts[s] /\ \A b \in validBlocks : (~notarCerts[s][b] /\ ~fastFinalCerts[s][b]))
```
**Status: ✅ CORRECT** - Properly enforces certificate uniqueness and mutual exclusion.

---

## TLA+ Specification Verification

**Your Current Configuration:**
```
Validators = {"v1", "v2", "v3", "v4"}
Slots = {1, 2, 3}  
Blocks = {"b1", "genesis"}
Byzantine = {"v4"}  // 13% stake < 20% ✅
```

**Critical Analysis:**

1. **Byzantine Constraint:** ✅ CORRECT
   - 15/(50+35+15+15) = 13% < 20%

2. **Certificate Thresholds:** ✅ CORRECT  
   - 80% = 92 stake units (requires 3+ correct validators)
   - 60% = 69 stake units (requires 2+ correct validators)

3. **Chain Consistency Logic:** ✅ CORRECT
   - `IsAncestor` function properly handles genesis case
   - Checks across different validators (v1, v2) not same validator

4. **State Constraints:** ⚠️ VERY RESTRICTIVE
   - Only 2 blocks total (genesis + 1)
   - Limits verification to minimal scenarios
   - May miss edge cases in larger configurations

**Recommendation:** Your TLA+ specification correctly implements all three safety properties according to the Alpenglow whitepaper. The mathematical foundations are sound and the implementation matches the formal requirements.