-------------------------------- MODULE pool --------------------------------
(*
 * Pool Implementation - Section 2.5, Definitions 12-16
 * Manages votes and certificates for each node
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    Nodes,              \* Set of all nodes
    Slots,              \* Set of slot numbers
    Blocks,             \* Set of block identifiers
    Byzantine,          \* Set of Byzantine nodes
    StakeWeights        \* Stake weight function

VARIABLES
    \* Vote storage (Definition 12)
    notarVotes,         \* notarVotes[n][s][v] = block that v voted notar for
    skipVotes,          \* skipVotes[n][s][v] = TRUE if v voted skip
    notarFallbackVotes, \* notarFallbackVotes[n][s][v] = up to 3 blocks v voted notar-fallback
    skipFallbackVotes,  \* skipFallbackVotes[n][s][v] = TRUE if v voted skip-fallback
    finalVotes,         \* finalVotes[n][s][v] = TRUE if v voted final
    
    \* Certificate storage (Definition 13)
    fastFinalCerts,     \* fastFinalCerts[n][s][b] = TRUE if fast-final cert for b
    notarCerts,         \* notarCerts[n][s][b] = TRUE if notar cert for b
    notarFallbackCerts, \* notarFallbackCerts[n][s][b] = TRUE if notar-fallback cert for b
    skipCerts,          \* skipCerts[n][s] = TRUE if skip cert exists
    finalCerts,         \* finalCerts[n][s] = TRUE if final cert exists
    
    \* Events (Definition 15)
    blockNotarizedEvents,   \* Events for BlockNotarized
    parentReadyEvents,      \* Events for ParentReady
    
    \* Fallback events (Definition 16)
    safeToNotarEvents,      \* SafeToNotar events
    safeToSkipEvents        \* SafeToSkip events

vars == <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
          fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
          blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

\* Calculate total stake of a set of validators
TotalStake(validatorSet) ==
    LET SumStake[S \in SUBSET Nodes] ==
        IF S = {} THEN 0
        ELSE LET v == CHOOSE x \in S : TRUE
             IN StakeWeights[v] + SumStake[S \ {v}]
    IN SumStake[validatorSet]

\* Get validators who voted notar for block b in slot s (as seen by node n)
NotarVotersFor(n, s, b) ==
    {v \in Nodes : notarVotes[n][s][v] = b}

\* Get all skip voters in slot s as seen by node n
SkipVotersIn(n, s) ==
    {v \in Nodes : skipVotes[n][s][v]}

\* Get validators who voted notar-fallback for block b
NotarFallbackVotersFor(n, s, b) ==
    {v \in Nodes : b \in notarFallbackVotes[n][s][v]}

\* Get all skip-fallback voters
SkipFallbackVotersIn(n, s) ==
    {v \in Nodes : skipFallbackVotes[n][s][v]}

\* Get final voters
FinalVotersIn(n, s) ==
    {v \in Nodes : finalVotes[n][s][v]}

\* Calculate notar(b) from Definition 16
NotarStake(n, s, b) ==
    TotalStake(NotarVotersFor(n, s, b))

\* Calculate skip(s) from Definition 16
SkipStake(n, s) ==
    TotalStake(SkipVotersIn(n, s))

\* Check certificate generation conditions (Table 6)
CanGenerateFastFinal(n, s, b) ==
    TotalStake(NotarVotersFor(n, s, b)) >= 80

CanGenerateNotar(n, s, b) ==
    TotalStake(NotarVotersFor(n, s, b)) >= 60

CanGenerateNotarFallback(n, s, b) ==
    TotalStake(NotarVotersFor(n, s, b) \cup NotarFallbackVotersFor(n, s, b)) >= 60

CanGenerateSkip(n, s) ==
    TotalStake(SkipVotersIn(n, s) \cup SkipFallbackVotersIn(n, s)) >= 60

CanGenerateFinal(n, s) ==
    TotalStake(FinalVotersIn(n, s)) >= 60

\* SafeToNotar condition (Definition 16)
SafeToNotarCondition(n, s, b) ==
    LET notar_b == NotarStake(n, s, b)
        skip_s == SkipStake(n, s)
    IN \/ notar_b >= 40
       \/ (skip_s + notar_b >= 60 /\ notar_b >= 20)

\* SafeToSkip condition (Definition 16)
SafeToSkipCondition(n, s) ==
    LET allBlocks == {b \in Blocks : NotarStake(n, s, b) > 0}
        maxNotar == IF allBlocks = {} THEN 0
                   ELSE CHOOSE x \in {NotarStake(n, s, b) : b \in allBlocks} :
                        \A y \in {NotarStake(n, s, b) : b \in allBlocks} : x >= y
        totalNotar == TotalStake(UNION {NotarVotersFor(n, s, b) : b \in Blocks})
        skip_s == SkipStake(n, s)
    IN skip_s + totalNotar - maxNotar >= 40

\* ============================================================================
\* TYPE INVARIANT
\* ============================================================================

TypeOK ==
    /\ notarVotes \in [Nodes -> [Slots -> [Nodes -> Blocks \cup {NULL}]]]
    /\ skipVotes \in [Nodes -> [Slots -> [Nodes -> BOOLEAN]]]
    /\ notarFallbackVotes \in [Nodes -> [Slots -> [Nodes -> SUBSET Blocks]]]
    /\ skipFallbackVotes \in [Nodes -> [Slots -> [Nodes -> BOOLEAN]]]
    /\ finalVotes \in [Nodes -> [Slots -> [Nodes -> BOOLEAN]]]
    /\ fastFinalCerts \in [Nodes -> [Slots -> [Blocks -> BOOLEAN]]]
    /\ notarCerts \in [Nodes -> [Slots -> [Blocks -> BOOLEAN]]]
    /\ notarFallbackCerts \in [Nodes -> [Slots -> [Blocks -> BOOLEAN]]]
    /\ skipCerts \in [Nodes -> [Slots -> BOOLEAN]]
    /\ finalCerts \in [Nodes -> [Slots -> BOOLEAN]]

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ notarVotes = [n \in Nodes |-> [s \in Slots |-> [v \in Nodes |-> NULL]]]
    /\ skipVotes = [n \in Nodes |-> [s \in Slots |-> [v \in Nodes |-> FALSE]]]
    /\ notarFallbackVotes = [n \in Nodes |-> [s \in Slots |-> [v \in Nodes |-> {}]]]
    /\ skipFallbackVotes = [n \in Nodes |-> [s \in Slots |-> [v \in Nodes |-> FALSE]]]
    /\ finalVotes = [n \in Nodes |-> [s \in Slots |-> [v \in Nodes |-> FALSE]]]
    /\ fastFinalCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ notarCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ notarFallbackCerts = [n \in Nodes |-> [s \in Slots |-> [b \in Blocks |-> FALSE]]]
    /\ skipCerts = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ finalCerts = [n \in Nodes |-> [s \in Slots |-> FALSE]]
    /\ blockNotarizedEvents = [n \in Nodes |-> <<>>]
    /\ parentReadyEvents = [n \in Nodes |-> <<>>]
    /\ safeToNotarEvents = [n \in Nodes |-> <<>>]
    /\ safeToSkipEvents = [n \in Nodes |-> <<>>]

\* ============================================================================
\* ACTIONS (Definition 12-13)
\* ============================================================================

\* Store received notarization vote (first one only)
StoreNotarVote(n, s, voter, block) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ voter \in Nodes
    /\ block \in Blocks
    /\ notarVotes[n][s][voter] = NULL  \* First vote only
    /\ notarVotes' = [notarVotes EXCEPT ![n][s][voter] = block]
    /\ UNCHANGED <<skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Store received skip vote (first one only)
StoreSkipVote(n, s, voter) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ voter \in Nodes
    /\ ~skipVotes[n][s][voter]
    /\ notarVotes[n][s][voter] = NULL  \* Haven't voted notar
    /\ skipVotes' = [skipVotes EXCEPT ![n][s][voter] = TRUE]
    /\ UNCHANGED <<notarVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Store notar-fallback vote (up to 3)
StoreNotarFallbackVote(n, s, voter, block) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ voter \in Nodes
    /\ block \in Blocks
    /\ Cardinality(notarFallbackVotes[n][s][voter]) < 3
    /\ notarFallbackVotes' = [notarFallbackVotes EXCEPT ![n][s][voter] = @ \cup {block}]
    /\ UNCHANGED <<notarVotes, skipVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Store skip-fallback vote (first one only)
StoreSkipFallbackVote(n, s, voter) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ voter \in Nodes
    /\ ~skipFallbackVotes[n][s][voter]
    /\ skipFallbackVotes' = [skipFallbackVotes EXCEPT ![n][s][voter] = TRUE]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Store final vote (first one only)
StoreFinalVote(n, s, voter) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ voter \in Nodes
    /\ ~finalVotes[n][s][voter]
    /\ finalVotes' = [finalVotes EXCEPT ![n][s][voter] = TRUE]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Generate Fast-Finalization Certificate (Table 6)
GenerateFastFinalCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ CanGenerateFastFinal(n, s, b)
    /\ ~fastFinalCerts[n][s][b]
    /\ fastFinalCerts' = [fastFinalCerts EXCEPT ![n][s][b] = TRUE]
    /\ notarCerts' = [notarCerts EXCEPT ![n][s][b] = TRUE]  \* Also generate notar cert
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Generate Notarization Certificate
GenerateNotarCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ CanGenerateNotar(n, s, b)
    /\ ~notarCerts[n][s][b]
    /\ notarCerts' = [notarCerts EXCEPT ![n][s][b] = TRUE]
    /\ blockNotarizedEvents' = [blockNotarizedEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, block |-> b])]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarFallbackCerts, skipCerts, finalCerts,
                   parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Generate Notar-Fallback Certificate  
GenerateNotarFallbackCert(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ CanGenerateNotarFallback(n, s, b)
    /\ ~notarFallbackCerts[n][s][b]
    /\ notarFallbackCerts' = [notarFallbackCerts EXCEPT ![n][s][b] = TRUE]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Generate Skip Certificate
GenerateSkipCert(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ CanGenerateSkip(n, s)
    /\ ~skipCerts[n][s]
    /\ skipCerts' = [skipCerts EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Generate Finalization Certificate
GenerateFinalCert(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ CanGenerateFinal(n, s)
    /\ ~finalCerts[n][s]
    /\ \E b \in Blocks : notarCerts[n][s][b]  \* Must have notarized block
    /\ finalCerts' = [finalCerts EXCEPT ![n][s] = TRUE]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* Emit SafeToNotar event (Definition 16)
EmitSafeToNotar(n, s, b) ==
    /\ n \in Nodes \ Byzantine
    /\ SafeToNotarCondition(n, s, b)
    /\ \* Node already voted but not for b
       (notarVotes[n][s][n] # NULL /\ notarVotes[n][s][n] # b) \/ skipVotes[n][s][n]
    /\ safeToNotarEvents' = [safeToNotarEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, block |-> b])]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToSkipEvents>>

\* Emit SafeToSkip event (Definition 16)
EmitSafeToSkip(n, s) ==
    /\ n \in Nodes \ Byzantine
    /\ SafeToSkipCondition(n, s)
    /\ \* Node already voted but not skip
       notarVotes[n][s][n] # NULL /\ ~skipVotes[n][s][n]
    /\ safeToSkipEvents' = [safeToSkipEvents EXCEPT ![n] = 
            Append(@, [slot |-> s])]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents>>

\* Emit ParentReady event (Definition 15)
EmitParentReady(n, s, parentBlock) ==
    /\ n \in Nodes \ Byzantine
    /\ s \in Slots
    /\ parentBlock \in Blocks
    /\ \* Has certificate for parent
       \E prevSlot \in Slots : 
           prevSlot < s /\ (notarCerts[n][prevSlot][parentBlock] \/ 
                            notarFallbackCerts[n][prevSlot][parentBlock])
    /\ \* Has skip certs for intermediate slots
       \A intermediateSlot \in Slots :
           (intermediateSlot > prevSlot /\ intermediateSlot < s) => skipCerts[n][intermediateSlot]
    /\ parentReadyEvents' = [parentReadyEvents EXCEPT ![n] = 
            Append(@, [slot |-> s, parent |-> parentBlock])]
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   fastFinalCerts, notarCerts, notarFallbackCerts, skipCerts, finalCerts,
                   blockNotarizedEvents, safeToNotarEvents, safeToSkipEvents>>

\* Broadcast certificate to all nodes
BroadcastCertificate(sender, certType, slot, block) ==
    /\ sender \in Nodes \ Byzantine
    /\ \* Certificate exists at sender
       CASE certType = "FastFinal" -> fastFinalCerts[sender][slot][block]
         [] certType = "Notar" -> notarCerts[sender][slot][block]
         [] certType = "NotarFallback" -> notarFallbackCerts[sender][slot][block]
         [] certType = "Skip" -> skipCerts[sender][slot]
         [] certType = "Final" -> finalCerts[sender][slot]
    /\ \* Update all other nodes
       CASE certType = "FastFinal" -> 
               fastFinalCerts' = [n \in Nodes |-> 
                   IF n # sender 
                   THEN [fastFinalCerts[n] EXCEPT ![slot][block] = TRUE]
                   ELSE fastFinalCerts[n]]
         [] certType = "Notar" ->
               notarCerts' = [n \in Nodes |-> 
                   IF n # sender 
                   THEN [notarCerts[n] EXCEPT ![slot][block] = TRUE]
                   ELSE notarCerts[n]]
         [] certType = "Skip" ->
               skipCerts' = [n \in Nodes |-> 
                   IF n # sender 
                   THEN [skipCerts[n] EXCEPT ![slot] = TRUE]
                   ELSE skipCerts[n]]
         [] OTHER -> UNCHANGED <<fastFinalCerts, notarCerts, skipCerts>>
    /\ UNCHANGED <<notarVotes, skipVotes, notarFallbackVotes, skipFallbackVotes, finalVotes,
                   notarFallbackCerts, finalCerts,
                   blockNotarizedEvents, parentReadyEvents, safeToNotarEvents, safeToSkipEvents>>

\* ============================================================================
\* NEXT STATE RELATION
\* ============================================================================

Next ==
    \/ \E n \in Nodes, s \in Slots, v \in Nodes, b \in Blocks :
        \/ StoreNotarVote(n, s, v, b)
        \/ StoreNotarFallbackVote(n, s, v, b)
        \/ GenerateFastFinalCert(n, s, b)
        \/ GenerateNotarCert(n, s, b)
        \/ GenerateNotarFallbackCert(n, s, b)
        \/ EmitSafeToNotar(n, s, b)
        \/ EmitParentReady(n, s, b)
        \/ BroadcastCertificate(n, "FastFinal", s, b)
        \/ BroadcastCertificate(n, "Notar", s, b)
        \/ BroadcastCertificate(n, "NotarFallback", s, b)
    \/ \E n \in Nodes, s \in Slots, v \in Nodes :
        \/ StoreSkipVote(n, s, v)
        \/ StoreSkipFallbackVote(n, s, v)
        \/ StoreFinalVote(n, s, v)
    \/ \E n \in Nodes, s \in Slots :
        \/ GenerateSkipCert(n, s)
        \/ GenerateFinalCert(n, s)
        \/ EmitSafeToSkip(n, s)
        \/ BroadcastCertificate(n, "Skip", s, NULL)
        \/ BroadcastCertificate(n, "Final", s, NULL)

Spec == Init /\ [][Next]_vars

\* ============================================================================
\* INVARIANTS
\* ============================================================================

\* Vote storage limits respected
VoteStorageLimits ==
    /\ \A n \in Nodes, s \in Slots, v \in Nodes :
        \* Only one notarization or skip vote
        (notarVotes[n][s][v] # NULL => ~skipVotes[n][s][v]) /\
        (~skipVotes[n][s][v] \/ notarVotes[n][s][v] = NULL)
    /\ \A n \in Nodes, s \in Slots, v \in Nodes :
        \* Up to 3 notar-fallback votes
        Cardinality(notarFallbackVotes[n][s][v]) <= 3

\* Certificate uniqueness
CertificateUniqueness ==
    \A n \in Nodes, s \in Slots :
        \* At most one block can be fast-finalized
        Cardinality({b \in Blocks : fastFinalCerts[n][s][b]}) <= 1

\* Certificate aggregation correctness
CertificateAggregation ==
    \A n \in Nodes, s \in Slots, b \in Blocks :
        \* Fast-final implies notar
        fastFinalCerts[n][s][b] => notarCerts[n][s][b]

=============================================================================