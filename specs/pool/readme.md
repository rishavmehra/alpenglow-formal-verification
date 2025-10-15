# Pool Mechanics (Math and Examples)

## Overview

The Pool tracks votes, aggregates stake, and generates certificates for finalization in Alpenglow consensus.
It ensures certificate uniqueness, safe fallback handling, and decentralized decision-making.

## Vote Types

* Notarization Vote → supports a block
* Skip Vote → bypasses a faulty or late block
* Notar-Fallback Vote → backup support for notarization
* Skip-Fallback Vote → backup support for skipping
* Final Vote → marks a block as final

## Certificate Generation

Certificates are produced when stake-weighted thresholds are met.

| Certificate Type  | Condition (Stake %)                     |
| ----------------- | --------------------------------------- |
| Fast-Finalization | Σ NotarVote ≥ 80%                       |
| Notarization      | Σ NotarVote ≥ 60%                       |
| Notar-Fallback    | Σ (NotarVote ∨ NotarFallbackVote) ≥ 60% |
| Skip              | Σ (SkipVote ∨ SkipFallbackVote) ≥ 60%   |
| Finalization      | Σ FinalVote ≥ 60%                       |

## Fallback Events

### SafeToNotar(s, b)

Condition:

```
notar(b) ≥ 40%
OR
(skip(s) + notar(b) ≥ 60% ∧ notar(b) ≥ 20%)
```

* notar(b) = stake for block b
* skip(s) = stake skipping slot s

### SafeToSkip(s)

Condition:

```
skip(s) + Σ notar(b) - max notar(b) ≥ 40%
```

* Σ notar(b) = total notar stake across all blocks (no double counting)
* max notar(b) = largest single block’s notar stake

## Mapping to TLA+ Specification

* Stake Calculation → `TotalStake(validatorSet)` = Σ stake
* Notarization Stake → `NotarStake(n, s, b)`
* Certificate Checks → `CanGenerateFastFinal(...)`, etc.
* Fallback Conditions → Directly match Definitions 12–16

## Worked Examples

### Fast-Finalization

* Formula: Σ NotarVote ≥ 80%
* Example: 4 nodes (25 each) → all vote = 100 ≥ 80 → Yes
* Counter-example: 3 nodes only = 75 < 80 → No

### Notar-Fallback

* Formula: Σ (NotarVote ∨ NotarFallbackVote) ≥ 60%
* Example: n1,n2 vote Notar (50), n3 Fallback (25) → 75 ≥ 60 → Yes
* Counter-example: n1 Notar (25), n2 Fallback (25) → 50 < 60 → No


### SafeToNotar

* Formula: `notar(b) ≥ 40` OR `(skip + notar ≥ 60 ∧ notar ≥ 20)`
* Example 1: notar=45, skip=0 → Safe
* Example 2: notar=25, skip=40 → 65 ≥ 60 and notar ≥ 20 → Safe
* Counter-example: notar=15, skip=40 → 55 < 60 → Not Safe


### SafeToSkip

* Formula: `skip + Σ notar - max notar ≥ 40`
* Example: notar(b1)=30, notar(b2)=20, notar(b3)=10, skip=10 → 10+70-30=50 ≥ 40 → Safe
* Counter-example: notar(b1)=50, notar(b2)=10, skip=10 → 10+70-50=30 < 40 → Not Safe
