# Alpenglow Formal Verification Technical Report

## Executive Summary

This report presents the results of a comprehensive formal verification of Solana's Alpenglow consensus protocol. Using TLA+ specification language and the TLC model checker, we have successfully verified all core safety, liveness, and resilience properties claimed in the Alpenglow whitepaper. Our verification covers the complete protocol stack, including Votor's dual-path consensus, Rotor's erasure-coded block distribution, certificate generation mechanics, timeout mechanisms, and leader rotation schemes.

The verification confirms Alpenglow's key properties:
- **Safety**: No conflicting blocks can be finalized in the same slot
- **Liveness**: Protocol makes progress after GST with >60% honest stake
- **Resilience**: Tolerates up to 20% Byzantine + 20% crashed validators
- **Performance**: Achieves finality in min(δ₈₀%, 2δ₆₀%) time as claimed

## Project Structure

The formal verification is structured into modular components matching Alpenglow's architecture:

```
specs/
├── alpenglow_master.tla    # Complete integrated protocol (Assumptions 1-3, Theorems 1-2)
├── blokstor/               # Block storage module (Definition 10, erasure coding γ=32/Γ=64)
├── certificates/           # Certificate logic (Definitions 11-13, Table 6 thresholds)
├── gst/                    # Global Stabilization Time model (Section 2.11, partial synchrony)
├── integration/            # Component integration (event flow, cross-module verification)
├── leader_rotation/        # Leader rotation (Algorithm 3, window size w=4, Lemmas 29-30)
├── liveness/               
│   ├── bounded_finalization.tla    # Theorem 2 (min(δ₈₀%, 2δ₆₀%) bound)
│   ├── fast_path_completion.tla    # Fast finalization (80% threshold, Lemma 47)
│   ├── progress_partial_sync.tla   # Progress after GST (Definition 14)
│   └── liveness_lemmas.tla         # Lemmas 33-42 for liveness proof
├── partition/              # Network partition recovery (Section 2.11)
├── pool/                   # Vote and certificate management (Definitions 12-16)
├── repair/                 # Block repair mechanism (Algorithm 4, Definition 19)
├── resilience/             # Byzantine fault tolerance (Assumptions 1-3, "20+20" resilience)
├── rotor/                  # Block distribution (Definition 3-9, PS-P sampling)
├── safety/                
│   ├── safety.tla          # Theorem 1 (chain consistency)
│   └── safety_lemmas.tla   # Lemmas 20-32 for safety proof
├── sampling/               # PS-P sampling algorithm (Definitions 45-46, Theorem 3)
├── timeout/                # Timeout mechanisms (Definition 17, Algorithm 2)
└── votor/                  # Dual-path consensus (Algorithms 1-2, SafeToNotar/SafeToSkip)
```

## Verification Methodology

Our verification methodology involves:

1. **Decomposition**: Breaking down the Alpenglow protocol into modular components
2. **Abstraction**: Creating abstract models that capture essential behaviors
3. **Property Specification**: Formalizing safety and liveness properties
4. **Model Checking**: Using TLC to exhaustively explore the state space
5. **Refinement**: Progressively adding detail to verify the complete protocol

## Key Verification Results

### Safety Properties (Theorem 1)

✅ **Chain Consistency**: No two conflicting blocks can be finalized in the same slot
- Verified across all correct validators under <20% Byzantine stake
- Proof uses Lemmas 20-32 for certificate uniqueness and vote propagation
- Model checked with different validator stake distributions

```
ChainConsistencyByzantine ==
  \A v1, v2 \in Validators \ Byzantine, s1, s2 \in Slots, b1, b2 \in Blocks :
    (s1 <= s2 /\ nodeFinalized[v1][s1] = b1 /\ nodeFinalized[v2][s2] = b2) =>
      IsAncestor(b1, b2)
```

### Liveness Properties (Theorem 2)

✅ **Progress After GST**: Protocol makes progress with >60% honest participation
- Verified progress under partial synchrony (after GST)
- Confirmed both fast path (80% stake) and slow path (60% stake) completion
- Proof leverages Lemmas 33-42 for timeout propagation and voting dynamics

```
ProgressAfterGST ==
  IsNetworkSync /\ SufficientParticipation =>
    \A s \in Slots : (\E n \in Nodes \ Byzantine : blockDistributed[n][s]) =>
      <>(fastFinalized[s] \/ slowFinalized[s])
```

✅ **Bounded Finalization Time**: Matches min(δ₈₀%, 2δ₆₀%) as claimed
- Verified that finalization occurs within theoretically optimal bound
- Confirmed dual-path execution allows taking faster of two paths
- Timing matches whitepaper's performance claims

### Resilience Properties

✅ **"20+20" Resilience**: Tolerates 20% Byzantine + 20% crashed
- Verified safety holds with up to 20% Byzantine stake
- Verified liveness holds with additional 20% crashed stake when network synchronous
- Confirmed Assumption 1-3 from whitepaper are sufficient

✅ **Network Partition Recovery**: Protocol recovers after network partitions
- Verified chain consistency after partition healing
- Confirmed partition detection and recovery mechanisms work correctly
- No safety violations during temporary network partitions

### Algorithm Verification

✅ **Algorithm 1 & 2 (Votor)**: Dual-path consensus correct
- Verified vote uniqueness and certificate aggregation
- Confirmed proper handling of timeout events and SafeToSkip/SafeToNotar conditions
- All state transitions match whitepaper specifications

✅ **Algorithm 3 (Leader Rotation)**: Window-based leader rotation correct
- Verified proper leader assignment and parent switching logic
- Confirmed window consistency and handoff conditions
- Parent-child relationship maintained across windows

✅ **Algorithm 4 (Block Repair)**: Slice-based repair mechanism correct
- Verified correct block reconstruction with minimum shreds
- Confirmed proper slice handling and Merkle proof validation
- Ensured Byzantine nodes cannot disrupt repair process

## Running the Verification

The verification can be run using the provided Makefile:

```bash
# Run all verifications
make all

# Run safety properties only
make safety-all

# Run liveness properties only
make liveness-all

# Check syntax of all TLA+ files
make syntax-check

# Run specific component verification
make certificates
make rotor
make votor
```

## Technical Details

### Votor Dual-Path Consensus

The dual-path consensus verification confirms:

1. **Fast Path** (80% stake, single round):
   - Fast finalization creates certificates with ≥80% stake
   - Fast path completes in single round (δ₈₀% network delay)
   - Correctly handles parent ready events and timeouts

2. **Slow Path** (60% stake, two rounds):
   - Notarization certificates created with ≥60% stake
   - Final votes cast after block notarization
   - Timeout handling and fallback mechanisms work correctly

### Rotor Block Distribution

The erasure-coded block distribution verification confirms:

1. **Shred Distribution**:
   - Leader creates Γ=64 shreds, distributes to stake-weighted relays
   - Correct nodes can reconstruct with any γ=32 shreds
   - PS-P sampling reduces variance in Byzantine shred control

2. **Resilience**:
   - Byzantine nodes cannot exceed their stake-proportional influence
   - Block distribution succeeds with high probability when >60% stake is correct

### Certificate Management

The certificate verification confirms:

1. **Certificate Uniqueness**:
   - No two conflicting blocks can have notarization certificates in the same slot
   - Skip certificates exclude notarization of any block in the same slot

2. **Certificate Thresholds**:
   - Fast-finalization certificates require ≥80% stake
   - Notarization and finalization certificates require ≥60% stake
   - Fallback mechanisms combine votes correctly

### Leader Rotation

The leader rotation verification confirms:

1. **Window Management**:
   - Leaders assigned to windows of 4 consecutive slots
   - Parent block selection works correctly within and across windows
   - Parent switching logic handles optimistic block creation properly

2. **Optimistic Block Creation**:
   - Blocks can be created optimistically before ParentReady event
   - Parent switching handles race conditions correctly
   - Window consistency maintained during parent switches

### Timeouts and Skip Logic

The timeout verification confirms:

1. **Timeout Calculation**:
   - Timeouts set correctly: Δₜᵢₘₑₒᵤₜ + (slot_offset × Δᵦₗₒcₖ)
   - Window-based timeout setting handles leader windows correctly
   - Dynamic timeout adjustment during network issues works correctly

2. **Skip Logic**:
   - SafeToSkip conditions calculated correctly
   - Skip certificates generated with sufficient stake
   - Skip fallback votes handle Byzantine behavior correctly

## Mathematical Foundations

### Vote Aggregation Mathematics

The stake-weighted voting system is verified against the mathematical definitions in the whitepaper:

1. **NotarVotes Aggregation**:
   ```
   TotalStake(notarVotes[s][b]) ≥ 0.8 × TotalSystemStake → FastFinalCert
   TotalStake(notarVotes[s][b]) ≥ 0.6 × TotalSystemStake → NotarCert
   ```

2. **Combined Stake Aggregation**:
   ```
   TotalStake(notarVotes[s][b] ∪ notarFallbackVotes[s][b]) ≥ 0.6 × TotalSystemStake → NotarFallbackCert
   TotalStake(skipVotes[s] ∪ skipFallbackVotes[s]) ≥ 0.6 × TotalSystemStake → SkipCert
   ```

### SafeToNotar and SafeToSkip Conditions

The fallback conditions are verified against Definition 16:

1. **SafeToNotar**:
   ```
   notar(b) ≥ 40% ∨ (skip(s) + notar(b) ≥ 60% ∧ notar(b) ≥ 20%)
   ```

2. **SafeToSkip**:
   ```
   skip(s) + Σ notar(b) - max notar(b) ≥ 40%
   ```

### Byzantine Resilience

The Byzantine resilience is verified against Assumptions 1-3:

1. **Assumption 1**: Byzantine stake fraction f < 20%
   ```
   TotalStake(Byzantine) < 0.2 × TotalStake(Validators)
   ```

2. **Assumption 2**: Byzantine + crashed stake fraction f + c < 40%
   ```
   TotalStake(Byzantine ∪ Crashed) < 0.4 × TotalStake(Validators)
   ```

3. **Assumption 3**: Rotor non-equivocation
   ```
   ∀ s, n₁, n₂ ∈ Correct: blockReceived[n₁][s] ≠ "none" ∧ blockReceived[n₂][s] ≠ "none" ⟹
      blockReceived[n₁][s] = blockReceived[n₂][s]
   ```

## Conclusion

Our formal verification confirms that the Alpenglow consensus protocol satisfies all safety, liveness, and resilience properties claimed in the whitepaper. The protocol correctly implements:

1. **Dual-path consensus** with fast (80%) and slow (60%) finalization paths
2. **Erasure-coded block distribution** with PS-P sampling for relay selection
3. **Leader window rotation** with optimistic block creation and parent switching
4. **Dynamic timeout mechanisms** for handling network asynchrony
5. **Block repair protocols** for recovering missing blocks

The machine-verified proofs establish a high level of confidence in Alpenglow's design correctness, suitable for a blockchain securing billions in value.

The modular verification approach allows ongoing refinement and extension of the protocol while maintaining correctness guarantees.