-------------------------------- MODULE cert --------------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS
  Validators,      \* Set of validator IDs
  Slots,           \* Set of slot numbers
  BlockHashes,     \* Set of possible block hashes
  NULL             \* Null value for missing blocks

VARIABLES
  votes,           \* votes[slot][validator] = record {type, blockHash}
  certificates,    \* certificates[slot] = set of certificate records
  stake            \* stake[validator] = stake weight of validator (Nat)

\* Vote and certificate types (Sec. 2.4)
VoteTypes == {"Notar", "NotarFallback", "Skip", "SkipFallback", "Final"}
CertTypes == {"NotarCert", "NotarFallbackCert", "SkipCert", "FastFinalCert", "FinalCert"}

\* Thresholds as percentages of total observed stake (80% fast, 60% regular)
FAST_FINAL_PCT == 80
CERT_PCT == 60

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
RECURSIVE TotalStake(_)
TotalStake(S) ==
  IF S = {} THEN 0
  ELSE LET v == CHOOSE x \in S : TRUE IN stake[v] + TotalStake(S \ {v})

TotStakeAll == TotalStake(Validators)

WeightedAtLeast(S, pct) ==
  TotalStake(S) * 100 >= pct * TotStakeAll

VoteWellTyped(rec) ==
  /\ rec.type \in VoteTypes \cup {"None"}
  /\ IF rec.type \in {"Notar","NotarFallback"}
     THEN rec.blockHash \in BlockHashes
     ELSE rec.blockHash = NULL

GetVoters(slot, voteType, blockHash) ==
  { v \in Validators :
      /\ votes[slot][v].type = voteType
      /\ (voteType \in {"Notar","NotarFallback"} => votes[slot][v].blockHash = blockHash)
  }

GetAllNotarVoters(slot, blockHash) ==
  GetVoters(slot, "Notar", blockHash) \cup GetVoters(slot, "NotarFallback", blockHash)

GetAllSkipVoters(slot) ==
  GetVoters(slot, "Skip", NULL) \cup GetVoters(slot, "SkipFallback", NULL)

\* Certificate generation conditions
CanGenerateNotarCert(slot, blockHash) ==
  WeightedAtLeast(GetVoters(slot, "Notar", blockHash), CERT_PCT)

CanGenerateNotarFallbackCert(slot, blockHash) ==
  WeightedAtLeast(GetAllNotarVoters(slot, blockHash), CERT_PCT)

CanGenerateSkipCert(slot) ==
  WeightedAtLeast(GetAllSkipVoters(slot), CERT_PCT)

CanGenerateFastFinalCert(slot, blockHash) ==
  WeightedAtLeast(GetVoters(slot, "Notar", blockHash), FAST_FINAL_PCT)

CanGenerateFinalCert(slot) ==
  WeightedAtLeast(GetVoters(slot, "Final", NULL), CERT_PCT)

(***************************************************************************)
(* Actions - SIMPLIFIED FOR CERTIFICATE FOCUS ONLY                         *)
(***************************************************************************)

\* Cast vote - simplified
CastVote(v, slot, voteType, blockHash) ==
  /\ votes[slot][v].type = "None"
  /\ voteType \in VoteTypes
  /\ ((voteType \in {"Notar","NotarFallback"}) => blockHash \in BlockHashes)
  /\ ((voteType \in {"Skip","SkipFallback","Final"}) => blockHash = NULL)
  /\ votes' = [votes EXCEPT ![slot][v] = [type |-> voteType, blockHash |-> blockHash]]
  /\ UNCHANGED <<certificates, stake>>

\* Generate certificates
GenerateNotarCert(slot, blockHash) ==
  /\ CanGenerateNotarCert(slot, blockHash)
  /\ ~\E c \in certificates[slot] : c.type = "NotarCert" /\ c.blockHash = blockHash
  /\ certificates' = [certificates EXCEPT ![slot] = 
       @ \cup {[type |-> "NotarCert", blockHash |-> blockHash]}]
  /\ UNCHANGED <<votes, stake>>

GenerateNotarFallbackCert(slot, blockHash) ==
  /\ CanGenerateNotarFallbackCert(slot, blockHash)
  /\ ~\E c \in certificates[slot] : c.type = "NotarFallbackCert" /\ c.blockHash = blockHash
  /\ certificates' = [certificates EXCEPT ![slot] = 
       @ \cup {[type |-> "NotarFallbackCert", blockHash |-> blockHash]}]
  /\ UNCHANGED <<votes, stake>>

GenerateSkipCert(slot) ==
  /\ CanGenerateSkipCert(slot)
  /\ ~\E c \in certificates[slot] : c.type = "SkipCert"
  /\ certificates' = [certificates EXCEPT ![slot] = 
       @ \cup {[type |-> "SkipCert", blockHash |-> NULL]}]
  /\ UNCHANGED <<votes, stake>>

\* FastFinalCert: When 80% NotarVotes -> create FastFinalCert
GenerateFastFinalCert(slot, blockHash) ==
  /\ CanGenerateFastFinalCert(slot, blockHash)
  /\ ~\E c \in certificates[slot] : c.type = "FastFinalCert" /\ c.blockHash = blockHash
  /\ certificates' = [certificates EXCEPT ![slot] = 
       @ \cup {[type |-> "FastFinalCert", blockHash |-> blockHash]}
         \cup {[type |-> "NotarCert", blockHash |-> blockHash]}]
  /\ UNCHANGED <<votes, stake>>

GenerateFinalCert(slot) ==
  /\ CanGenerateFinalCert(slot)
  /\ \E bh \in BlockHashes :
       \E c \in certificates[slot] : c.type = "NotarCert" /\ c.blockHash = bh
  /\ ~\E c \in certificates[slot] : c.type = "FinalCert"
  /\ certificates' = [certificates EXCEPT ![slot] = 
       @ \cup {[type |-> "FinalCert", blockHash |-> NULL]}]
  /\ UNCHANGED <<votes, stake>>

(***************************************************************************)
(* Init and Next - MINIMAL                                                 *)
(***************************************************************************)
Init ==
  /\ votes = [s \in Slots |-> [v \in Validators |-> [type |-> "None", blockHash |-> NULL]]]
  /\ certificates = [s \in Slots |-> {}]
  /\ stake = [v \in Validators |-> 20]

Next ==
  \/ \E v \in Validators, s \in Slots, vt \in VoteTypes, bh \in BlockHashes \cup {NULL} :
       CastVote(v, s, vt, bh)
  \/ \E s \in Slots, bh \in BlockHashes :
       \/ GenerateNotarCert(s, bh)
       \/ GenerateNotarFallbackCert(s, bh)
       \/ GenerateFastFinalCert(s, bh)
  \/ \E s \in Slots :
       \/ GenerateSkipCert(s)
       \/ GenerateFinalCert(s)

Spec == Init /\ [][Next]_<<votes, certificates, stake>>

(***************************************************************************)
(* CERTIFICATE-FOCUSED INVARIANTS ONLY                                     *)
(***************************************************************************)
TypeInvariant ==
  /\ \A s \in Slots, v \in Validators : VoteWellTyped(votes[s][v])
  /\ \A s \in Slots : certificates[s] \subseteq [type: CertTypes, blockHash: BlockHashes \cup {NULL}]
  /\ \A v \in Validators : stake[v] \in Nat

\* UNIQUENESS: At most one notarization per slot
UniqueNotarizationBoth ==
  \A s \in Slots :
    LET Cs == { c \in certificates[s] : c.type \in {"NotarCert","NotarFallbackCert"} } IN
    LET BH == { c.blockHash : c \in Cs } IN
      Cardinality(BH \ {NULL}) <= 1

\* EXCLUSION: Skip certificates exclude notarization certificates
NoSkipWithAny ==
  \A s \in Slots :
    ~(\E c \in certificates[s] : c.type = "SkipCert") \/
    ~(\E c \in certificates[s] : c.type \in {"NotarCert","NotarFallbackCert","FastFinalCert"})

\* UNIQUENESS: One certificate per type per slot
OneCertPerType ==
  \A s \in Slots, t \in CertTypes :
    Cardinality({ c \in certificates[s] : c.type = t }) <= 1

\* AGGREGATION: NotarFallback certificates require 60% combined stake
FallbackAggregation ==
  \A s \in Slots, bh \in BlockHashes :
    (\E c \in certificates[s] : c.type = "NotarFallbackCert" /\ c.blockHash = bh)
    => WeightedAtLeast(GetAllNotarVoters(s, bh), CERT_PCT)

\* AGGREGATION: Skip certificates require 60% combined stake  
SkipAggregation ==
  \A s \in Slots :
    (\E c \in certificates[s] : c.type = "SkipCert")
    => WeightedAtLeast(GetAllSkipVoters(s), CERT_PCT)

\* FAST FINALIZATION: FastFinalCert requires 80% NotarVotes
FastFinalAggregation ==
  \A s \in Slots, bh \in BlockHashes :
    (\E c \in certificates[s] : c.type = "FastFinalCert" /\ c.blockHash = bh)
    => WeightedAtLeast(GetVoters(s, "Notar", bh), FAST_FINAL_PCT)
FastFinalImpliesNotar ==
  \A s \in Slots :
    (\E c \in certificates[s] : c.type = "FastFinalCert") =>
    (\E bh \in BlockHashes :
       \E c1 \in certificates[s] : c1.type = "FastFinalCert" /\ c1.blockHash = bh
       /\ \E c2 \in certificates[s] : c2.type = "NotarCert" /\ c2.blockHash = bh)

=============================================================================