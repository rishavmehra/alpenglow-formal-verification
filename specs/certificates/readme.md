# Mathematical Foundation for Alpenglow Certificate Properties

## **1. Stake-Weighted Voting Model**

### **Mathematical Definition**
```
Validators = {v₁, v₂, v₃}
Stake distribution: stake[vᵢ] = sᵢ ∈ ℕ⁺  
Total stake: S_total = Σᵢ sᵢ
```

**Your TLA+ Constants:**
```tla
Validators = {"v1", "v2", "v3"}
stake = [v1 |-> 20, v2 |-> 20, v3 |-> 20]
S_total = 60
```

### **Threshold Functions**
```
WeightedAtLeast(V_subset, threshold_pct) ≡ 
  (Σ_{v∈V_subset} stake[v]) × 100 ≥ threshold_pct × S_total
```

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
WeightedAtLeast(S, pct) ==
  TotalStake(S) * 100 >= pct * TotStakeAll
```

## **2. Certificate Generation Mathematics**

### **NotarCert Generation**
**Condition:** `≥60% stake voted "Notar" for same block`
```
CanGenerateNotarCert(s, h) ≡ 
  WeightedAtLeast({v : votes[s][v] = ⟨"Notar", h⟩}, 60)
```

**Example:** 
- v1, v2 vote Notar for blockA → stake = 40 → 40×100 = 4000 < 60×60 = 3600 → **FALSE**
- v1, v2, v3 vote Notar for blockA → stake = 60 → 60×100 = 6000 ≥ 60×60 = 3600 → **TRUE**

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
CanGenerateNotarCert(slot, blockHash) ==
  WeightedAtLeast(GetVoters(slot, "Notar", blockHash), CERT_PCT)
```

### **FastFinalCert Generation**
**Condition:** `≥80% stake voted "Notar" for same block`
```
CanGenerateFastFinalCert(s, h) ≡ 
  WeightedAtLeast({v : votes[s][v] = ⟨"Notar", h⟩}, 80)
```

**Example:**
- All 3 validators vote Notar → stake = 60 → 60×100 = 6000 ≥ 80×60 = 4800 → **TRUE**
- Only 2 validators vote Notar → stake = 40 → 40×100 = 4000 < 80×60 = 4800 → **FALSE**

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
CanGenerateFastFinalCert(slot, blockHash) ==
  WeightedAtLeast(GetVoters(slot, "Notar", blockHash), FAST_FINAL_PCT)
```

### **NotarFallbackCert Generation**
**Condition:** `≥60% combined stake voted "Notar" OR "NotarFallback" for same block`
```
CanGenerateNotarFallbackCert(s, h) ≡ 
  WeightedAtLeast({v : votes[s][v] ∈ {⟨"Notar", h⟩, ⟨"NotarFallback", h⟩}}, 60)
```

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
GetAllNotarVoters(slot, blockHash) ==
  GetVoters(slot, "Notar", blockHash) ∪ GetVoters(slot, "NotarFallback", blockHash)
```

## **3. Uniqueness Properties Mathematics**

### **Block Uniqueness per Slot**
**Property:** At most one block can be notarized per slot
```
∀ slot s: |{h : ∃ NotarCert(s,h) ∨ NotarFallbackCert(s,h)}| ≤ 1
```

**Proof Sketch:** If two blocks h₁ ≠ h₂ both get notarized in slot s, then:
- Block h₁ needs ≥60% stake
- Block h₂ needs ≥60% stake  
- Total needed: ≥120% stake
- But total available = 100% → **CONTRADICTION**

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
UniqueNotarizationBoth ==
  ∀ s ∈ Slots:
    LET Cs == {c ∈ certificates[s] : c.type ∈ {"NotarCert","NotarFallbackCert"}}
        BH == {c.blockHash : c ∈ Cs}
    IN Cardinality(BH \ {NULL}) ≤ 1
```

### **Certificate Type Uniqueness**
**Property:** One certificate per type per slot
```
∀ slot s, type t: |{c : c ∈ certificates[s] ∧ c.type = t}| ≤ 1
```

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
OneCertPerType ==
  ∀ s ∈ Slots, t ∈ CertTypes:
    Cardinality({c ∈ certificates[s] : c.type = t}) ≤ 1
```

### **Skip Exclusion Property**
**Property:** Skip certificates exclude notarization certificates
```
∀ slot s: ¬(∃ SkipCert(s) ∧ ∃ (NotarCert(s,h) ∨ NotarFallbackCert(s,h) ∨ FastFinalCert(s,h)))
```

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
NoSkipWithAny ==
  ∀ s ∈ Slots:
    ¬(∃ c ∈ certificates[s] : c.type = "SkipCert") ∨
    ¬(∃ c ∈ certificates[s] : c.type ∈ {"NotarCert","NotarFallbackCert","FastFinalCert"})
```

## **4. Fast Finalization Implication**
**Property:** FastFinalCert implies NotarCert exists
```
∀ slot s: (∃ FastFinalCert(s,h)) ⟹ (∃ NotarCert(s,h))
```

**Mathematical Justification:**
- FastFinalCert requires ≥80% Notar votes
- NotarCert requires ≥60% Notar votes  
- 80% ≥ 60% → If FastFinal condition met, Notar condition also met

**Your TLA+ Implementation:** ✓ **CORRECT**
```tla
FastFinalImpliesNotar ==
  ∀ s ∈ Slots:
    (∃ c ∈ certificates[s] : c.type = "FastFinalCert") ⟹
    (∃ bh ∈ BlockHashes:
       ∃ c1 ∈ certificates[s] : c1.type = "FastFinalCert" ∧ c1.blockHash = bh ∧
       ∃ c2 ∈ certificates[s] : c2.type = "NotarCert" ∧ c2.blockHash = bh)
```

## **5. Concrete Example Verification**

**Scenario:** All 3 validators vote Notar for blockA in slot 1

**Step-by-step:**
1. **Initial:** `votes[1] = {v1→⟨"None",NULL⟩, v2→⟨"None",NULL⟩, v3→⟨"None",NULL⟩}`
2. **After votes:** `votes[1] = {v1→⟨"Notar","blockA"⟩, v2→⟨"Notar","blockA"⟩, v3→⟨"Notar","blockA"⟩}`
3. **Stake calculation:** `TotalStake({v1,v2,v3}) = 60`
4. **Threshold checks:**
   - `60×100 ≥ 60×60` → `6000 ≥ 3600` → **NotarCert: TRUE**
   - `60×100 ≥ 80×60` → `6000 ≥ 4800` → **FastFinalCert: TRUE**
5. **Certificate generation:** Both NotarCert and FastFinalCert created for blockA
6. **Invariant verification:** All uniqueness properties satisfied
