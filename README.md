# Internally indexed coherent ascending power hierarchy — completed

The all-internal-index construction is now complete. It includes one
total external coherent F over the whole internal omega, actual internal
tier and empty-object graphs, and full NF. The three principal endpoints are:

* `StrictHomogeneity.RealEmpty.boffa_to_internal_hierarchy`
* `StrictHomogeneity.RealEmpty.InternalExact.boffa_to_internal_exact`
* `StrictHomogeneity.RealEmpty.InternalExact.internal_exact_to_NF`

The combined theorem is
`StrictHomogeneity.RealEmpty.InternalExact.end_to_end`.
See [the complete proof outline](INTERNAL-INDEX-PROOF.md) and
[verification scope](GLOBAL-SHIFT-STATUS.md).

The proof is relative to first-order satisfiability of Boffa-ZF.
All assembly obligations of the earlier checkpoints are discharged,
including the covering chain, all internal indices, recoded graph
transport, global glue and the actual interpreted NF.

The following legacy section describes the earlier externally
standard-indexed theorem; it remains in the repository for comparison.

---

# Coherent ascending power hierarchy with genuinely empty objects

**Relative consistency from Boffa–ZF, with an interpretation of full NF.**
The original marked hierarchy remains in the repository as a dependency and
historical comparison (see README-legacy.md). The new result has a different
target theory: the distinguished empty objects have no members at all.

## Language and exact axioms

Logical equality; one binary membership relation `∈`; one total unary
function `F`; constants `P_i` for each external natural i ≥ 0 and `e_n`
for each external natural n ≥ 1. In the Lean encoding `Name.emptyCode i`
denotes e_(i+1). There is no internal index variable, urelement predicate,
extra membership relation, tag constant, or second shift.

Abbreviations (not primitives): NE(a) means ∃x(x∈a); Sub(a,b) means
∀x(x∈a → x∈b). All the following are finitary first-order sentences or
schemata of such sentences.

1. **Nonempty extensionality:** ∀a∀b((NE(a) ∧ ∀x(x∈a ↔ x∈b)) → a=b).
2. **Empty object:** ∃a∀x ¬(x∈a).
3. **Pairing:** ∀a∀b∃c∀x(x∈c ↔ (x=a ∨ x=b)).
4. **Union:** ∀a∃b∀x(x∈b ↔ ∃y(y∈a ∧ x∈y)).
5. **Power Set:** ∀a∃b∀x(x∈b ↔ Sub(x,a)). In particular this collects
   every empty object, not just one chosen representative.
6. **Infinity:** ∃a((∃e(e∈a ∧ ¬NE(e))) ∧
   ∀x(x∈a → ∃y(y∈a ∧ ∀z(z∈y ↔ (z∈x ∨ z=x))))).
7. **Foundation:** ∀a(NE(a) → ∃y(y∈a ∧ ∀z(z∈y → ¬(z∈a)))).
8. **Separation:** for each pure membership/equality formula φ(x,p̄),
   ∀p̄∀a∃b∀x(x∈b ↔ (x∈a ∧ φ(x,p̄))), with b fresh.
9. **Replacement:** for each pure membership/equality formula φ(x,y,p̄),
   ∀p̄∀a((∀x(x∈a → ∃!y φ(x,y,p̄))) →
   ∃b∀y(y∈b ↔ ∃x(x∈a ∧ φ(x,y,p̄)))), with b fresh.
10. **Empty representatives:** ∀x ¬(x∈e_n), each n ≥ 1.
11. **Marker placement:** e_n∈P_n, each n ≥ 1.
12. **Distinct empties:** e_n≠e_m, each 1 ≤ n < m.
13. **Positive powers with one empty:** ∀y(y∈P_(i+1) ↔
    ((NE(y) ∧ Sub(y,P_i)) ∨ y=e_(i+1))), each i ≥ 0.
14. **Tier disjointness:** ∀x(x∈P_i → ¬(x∈P_j)), each i < j.
15. **Shift range:** ∀x(x∈P_i → F(x)∈P_(i+1)), each i ≥ 0.
16. **Shift injectivity:** ∀x∀y((x∈P_i ∧ y∈P_i ∧ F(x)=F(y)) → x=y),
    each i ≥ 0.
17. **Shift surjectivity:** ∀y(y∈P_(i+1) → ∃x(x∈P_i ∧ F(x)=y)),
    each i ≥ 0.
18. **Direct-image coherence:** ∀y(y∈P_(i+1) → ∀u(u∈F(y) ↔
    ∃x(x∈y ∧ F(x)=u))), each i ≥ 0.

Here ∃! is the usual first-order expansion of unique existence; p̄ is any
fixed finite parameter tuple. Axioms 8–9 exclude F and all new constants
from the scheme language (arbitrary objects may be supplied as parameters).
No Choice and no off-tier axiom for F are imposed. The model construction
chooses F(x)=x outside the union of the tiers. The theory itself implies
F(P_i)=P_(i+1) (theorem `shift_tier`) and F(e_n)=e_(n+1) (theorem `shift_empty`).

## Proof outline

Let (M,E) be a source model of Boffa–ZF. The existing source construction
in `ExactBoffa.lean` and `WeakBoffa.lean` supplies internal full powerset
stages B_i and coherent external bijections B_i → B_(i+1). The proof here
changes the ambient interpretation of membership, not the target axioms.

### 1. Recoding the ambient universe

In the source let w be its internal omega, 0 its empty set, and
L = P(P(w)). Write c(n,m) = {L,⟨n,m⟩} for n,m in w, using ordinary source
Kuratowski ordered pairs. Every ordered pair lies in L; L is transitive;
the codes lie outside L ∪ {L}, and are pairwise distinct and nonzero.

Define the pure-definable map g by shifting each code c(n,m) to
c(n,m+1), and fixing every other object. It is injective. Define h on its
range by inversion and on its complement by h(y)=0. Then h(g(a))=a,
and g(h(y))=y whenever h(y)≠0. The zero fiber consists precisely of 0
and c(n,0) for n in w, an internal set.

On the same underlying carrier define R(x,y) iff E(x,h(y)).
Every old extension E(-,a) is represented by g(a). Extensionality for
nonempty objects follows from injectivity of the nonzero fibers of h.
The original pairing and union constructions and the pure definability
of h give Pairing and Union. For Power Set of y, take the source union of
the zero fiber and g[P(h(y))], then represent that union by g. This
collects all empty objects as well as all nonempty subsets. Pure formulas
in R translate into pure source formulas, giving full Separation and
local-domain Replacement. Internal omega and its members are unaffected,
giving Infinity. For Foundation, use the transitive source set
D=L∪{L}. No code belongs to D; if h(y)≠y then all R-members of y lie in D.
For a nonempty extension A=h(a), if A∩D is nonempty take an E-minimal
element of that intersection; otherwise take an E-minimal element of A.
In both cases that element is R-minimal in A.

### 2. Recoding the levels

Use 0 as a reserved empty object outside all tiers. Map each x in B_0
to g({0,{x}}) and take the internal image T_0. For n≥0 let the marker
for P_(n+1) be c(n,0) (n is the standard numeral in the source). From T_n
take its full source powerset and replace source zero by that marker
and each other member z by g(z), obtaining T_(n+1). Put P_n=g(T_n).
The map for each successor is injective and h recovers its payload,
including the empty case. Therefore P_(n+1) contains exactly the
nonempty R-subsets of P_n and its designated genuinely empty marker.

All base members contain the reserved 0; none of the tiers contains 0.
This separates the base from the other tiers. At positive tiers an empty
member is exactly its designated marker; a common nonempty member of two
tiers would provide a member of both predecessor tiers. Induction gives
pairwise disjointness.

Lift the internal bijections B_n → T_n over source full powersets using
pure Separation, then compose with the recoding above. Transport the source
coherent shift along these bijections and glue the resulting tierwise
bijections by disjointness, fixing off-tier objects. Coherence is the full
direct-image formula over all R-members, including empty markers.

### 3. Interpretation of NF

For *any* model of the exact target theory, take the domain
D = {x : x∈P_0} and interpret x∈_NF y iff x∈F(y).
The designated empty object at each positive tier is the sole empty
representative there. Thus extensionality holds on each tier. Any pure
definable subset of a tier is represented at the next tier by Separation
and the positive powerset axiom (using the designated marker when empty).
Coherent bijections allow each stratified variable to be moved to the
tier given by a stratification, shifted upward enough to avoid negative
indices. Atomic membership becomes actual membership; equality is
preserved by the bijections. Induction on the formula, relativizing
quantifiers to their types, establishes typed predication and then
all stratified comprehension instances in the collapsed structure.
The unique NF empty is the inverse image of e_1 under F|P_0.

## Formal verification

Lean 4.24.0, mathlib v4.24.0, pinned dependencies in lake-manifest.json.
Run `bash scripts/verify.sh` after `lake exe cache get
Mathlib.ModelTheory.Satisfiability Mathlib.Tactic` (one command on one line).

New files:
- EmptyRecoding.lean — pure definable g, h, zero fiber, all ambient axioms.
- EmptyHierarchy.lean — recoding, disjointness, shift and direct-image coherence.
- EmptyExact.lean — exact finitary FOL theory, model satisfaction, interpretation
  for every target model, F(P_i)=P_(i+1), interpreted empty and final endpoint.

Main endpoint:
`StrictHomogeneity.RealEmpty.Exact.final`. Its premise is the satisfiability
of the exact Boffa–ZF theory with the ordinary rank-comparison formula
defined in MarkedRank. Its conclusion is satisfiability of both the new
theory and full NF. The relative syntactic consistency statement follows
by the standard first-order soundness and completeness theorems; a
separate arithmetization of the consistency predicate is not claimed.

The old marked hierarchy remains distinct and should not be confused with
this result. Its marker exclusion in the internal reusable predication
lemma becomes redundant for the new genuinely empty objects, and
`interpret_model` explicitly proves the NF relation is ordinary membership
in F(y), with no exception.

## Internal index extension

The completed all-internal-index result supersedes the partial checkpoints.
See the first section of this README, [INTERNAL-INDEX-PROOF.md](INTERNAL-INDEX-PROOF.md),
and [GLOBAL-SHIFT-STATUS.md](GLOBAL-SHIFT-STATUS.md).
