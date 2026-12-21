# Relative consistency of the corrected transitive-exclusion hierarchy

## Statement

The source is Boffa–ZF as defined in Marked.Rank.BoffaZF: pure ZF, plus a
total bijective membership automorphism with the specified Scott-cardinal
power shift. No separation or replacement with the automorphism is used.

The target is the literal first-order theory InternalTCConsistency.Theory
(in the language with equality, a binary membership relation and one
total unary function F). Start with the theory in InternalSimpleFO, including
its pure ambient axioms and extensionality for nonempty objects. Replace
tier disjointness by the following clauses, leaving all other clauses intact.
Here P and e denote the existentially quantified internally set-coded graphs,
z the chosen genuine empty set, and w the least inductive set.

1. For every n in w and x,y in P(n), not Desc(y,x). Here Desc(y,x) means
   that y belongs to every transitive set containing every member of x.
2. Every memberless object is either z or e(n) for some positive n in w.
3. For every n in w, z does not belong to P(n).

The empty objects e(n) remain distinct and memberless, and occur in their
respective tiers by the unchanged power transition. The genuine empty set z
is distinguished by the witnesses, and is distinct from every e(n).
This is not ordinary ZF extensionality for all objects. Foundation remains
the usual nonempty-set Foundation. The predicates and graphs above are
not additional primitive symbols.

## Construction

Use the saturated Boffa source and seed a as in the earlier proof. Choose
a transitive source set b containing a as an element, using ZF. In the
source membership let B = b union omega, B+ = B union {B},
C = powerset(B+), and L = powerset(C). Each is transitive.

For internal natural indices i,j form the distinct codes {L, <i,j>}, using
ordinary set-coded ordered pairs. The definable injective recoding g advances
j by one on these codes and fixes other objects; its partial inverse h maps
non-range objects to zero. Define recoded membership by R(y,x) iff y
belongs to h(x) in the source. As in the earlier construction, the exact
memberless objects are zero and the codes with j=0. The codes are outside L.
The lower transitive regions are preserved, which is used in the prior
verification of Foundation and the other ambient axioms.

Replace the base coding by g({zero,{B,x}}) for source x in a. Since x is
in B, {B,x} is in C and the outer pair is in L, hence g fixes it. The
outer pair is not in C: otherwise {B,x} would belong to B+; either it is
in B, which implies B belongs to itself by transitivity, or it equals B,
which has the same impossible consequence. Thus every base object lies
outside C and has all its R-members within C.

All tiers avoid C, by pure internal induction. The base case was just
proved. A nonempty successor-tier object has a member in the preceding
tier; if the object belonged to C, transitivity and agreement of R with
source membership on C would put its member in C. The memberless
successor marker lies outside L and therefore outside C. This induction
applies even to nonstandard internal natural indices. The old internal
tier-disjointness proof is also retained.

For each internal n form the source set U_n consisting of C together
with all source extensions of the preceding tiers (j < n).
This exists by pure replacement and union on the internal initial
segment, not by an external iteration. Its recoded representative g(U_n)
is R-transitive: members of C stay in C; members of objects in a preceding
tier are either in C or in a strictly earlier tier. All members of
every x in P(n) belong to g(U_n). No element of P(n) belongs to g(U_n),
by avoidance of C and pairwise disjointness. Consequently, the defining
universal condition Desc(y,x) fails whenever x,y belong to P(n).

The previous covering-chain and coherent-shift construction now applies
with the buffered base. All shifts, successor-power equations, and
coherence conditions are established as before. Pure elementarity
transfers the transitive exclusion and exact classification of empties to
the final hull. Since zero lies outside every tier, the exhaustion clause
has precisely the extra alternative needed to avoid the earlier
contradiction.

## Lean correspondence and scope

- Marked.Rank.transitive_container: existence of b.
- RealEmpty.baseMap_eq_tag, base_out_safe, base_sub_safe: buffered base.
- RealEmpty.all_out_safe: internal induction avoiding C.
- RealEmpty.lower_tier_set, tier_member_container, internal_tc_exclusion:
  transitive witness argument at every internal index.
- RealEmpty.final_tc_exclusion, recoded_empty_edge, final_empty_edge:
  transfer and classification.
- RealEmpty.InternalTCConsistency.final_realize: literal FO target axioms.
- RealEmpty.InternalTCConsistency.boffa_to_revised_hierarchy: existence of
  a model of this theory equipped with the already verified full NF
  interpretation (the nf field of InternalHierarchy).
- RealEmpty.InternalTCConsistency.boffa_to_revised: source satisfiability
  implies target satisfiability. Applying ordinary first-order soundness
  and completeness externally gives the relative consistency implication.

This is a model-construction theorem, not a claim that all arbitrary
models of the weakened target were newly proved to interpret NF. The
constructed model in fact retains pairwise disjointness as an additional
property. The historical paper is not a manuscript of this new proof.
