# Historical documentation (not the internally indexed target)

The following sections preserve the two earlier externally indexed formulations. For the current internally indexed theory, see [README.md](README.md).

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

---

# Coherent ascending powers with marked empty representatives

This Lean project establishes the relative satisfiability of the exact first-order hierarchy from Boffa-ZF, and its direct interpretation of full NF. It uses one external total shift (F), not a graph which is a set of the ambient ZF model.

## Exact signature and axioms

The language has logical equality; the binary relation `∈`; the unary function `F`; constants A, ω, P_i, n_i, and e_i for each external natural i (the e_i notation denotes the empty representative at P_(i+1)). All axioms and individual schema instances are finite first-order sentences. There is no internal index variable for the family of tier constants.

The first nine axiom groups are the ordinary pure ZF Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation, full Separation and full Replacement (only formulas of the pure membership language in the last two). No Choice and no F-Separation/F-Replacement are assumed.

Definitions: Sub(x,y) means ∀t(t∈x → t∈y). Pair(p,x,y) means ∀t(t∈p ↔ t=x ∨ t=y). Succ(x,y) means ∀t(t∈y ↔ t∈x ∨ t=x). Ind(s) means n_0∈s ∧ ∀x(x∈s → ∀y(Succ(x,y) → y∈s)). Equino(a,b) means ∃g such that for each x∈a there is a unique y∈b with ⟨x,y⟩∈g and for each y∈b there is a unique x∈a with ⟨x,y⟩∈g; ⟨x,y⟩ is the Kuratowski pair {{x},{x,y}}, definable using Pair. Extraneous graph entries are immaterial; pure Separation discards them. These are abbreviations only.

10. Zero: ∀x ¬x∈n_0.
11. Numerals: Succ(n_i,n_(i+1)), each i.
12. First empty representative: e_0=n_0.
13. Later empty representatives: Pair(e_(i+1),n_0,n_(i+1)), each i.
14. Natural numbers: ∀x(x∈ω ↔ ∀s(Ind(s) → x∈s)).
15. Infinite base: ∀n(n∈ω → ¬Equino(n,A)).
16. Base tier: ∀y(y∈P_0 ↔ ∃x∃s(x∈A ∧ Pair(s,x,x) ∧ Pair(y,n_0,s))).
17. First power: ∀y(y∈P_1 ↔ Sub(y,P_0)).
18. Marked powers: ∀y(y∈P_(i+2) ↔ ((Sub(y,P_(i+1)) ∧ y≠n_0) ∨ y=e_(i+1))), each i.
19. Disjointness: ∀x(x∈P_i → ¬x∈P_j), each i<j.
20. Shift range: ∀x(x∈P_i → F(x)∈P_(i+1)), each i.
21. Shift injectivity: ∀x∀y((x∈P_i ∧ y∈P_i ∧ F(x)=F(y)) → x=y), each i.
22. Shift surjectivity: ∀y(y∈P_(i+1) → ∃x(x∈P_i ∧ F(x)=y)), each i.
23. Coherence: ∀x∀y((x∈P_i ∧ y∈P_(i+1)) → ((x∈y ∧ y≠e_i) ↔ (F(x)∈F(y) ∧ F(y)≠e_(i+1)))), each i.

Thus P0={{∅,{x}}:x∈A}, P1=P(P0), P2=(P(P1)−{∅})∪{{∅,1}}, P3=(P(P2)−{∅})∪{{∅,2}}, etc. e_0=∅, e_1={∅,1}, e_2={∅,2}, etc. There are no auxiliary payload tiers in the target signature.

The notation E_i(x,y) abbreviates x∈P_i ∧ y∈P_(i+1) ∧ x∈y ∧ y≠e_i. Suppressing the tier conditions where the types are specified yields the formula used in axiom 23. The marker exclusion is essential: e_1 contains ∅, which belongs to P1, yet e_1 is supposed to represent the empty subset. A single global relation on an external union of the tiers need not be a first-order definable relation. The indexed formulas are finite. On ordinary nonempty subsets, coherence is exactly the direct-image equation with F; on empty representatives it instead gives F(e_i)=e_(i+1).

## Proof

In a model M of pure ZF + the three Boffa axioms (j bijective, membership automorphism, and a Scott cardinal κ shifted to the Scott cardinal of the powerset of a representative a∈κ), obtain an internally coded bijection j(a) → P(a). The source comparator is the usual strict rank comparison: some cumulative hierarchy level contains x but not y. The main theorem is uniform in the choice of pure rank-comparison formula, and the file MarkedRank instantiates it.

Put B_0=a and B_(i+1)=P(B_i). Applying j and lifting internal bijections to powersets by pure Separation produces external bijections s_i:B_i→B_(i+1) with x∈y iff s_i(x)∈s_(i+1)(y). The source a is internally infinite: the imported theorem boffa_not_finite proves this by internally coloring finite-cardinal power edges in two colors, each edge flipping the color, while j preserves the pure definable coloring. The proof covers nonstandard natural numbers of M, not just standard finite ordinals.

Choose A={{x}:x∈a}; this specific witness ensures disjointness. The internal bijection a→P0 is x↦{∅,{{x}}}. Extend the recoding inductively. If h_i:B_i→P_i is an internally coded bijection, its powerset lift maps y to h_i[y]. At the transition to P1 leave the full powerset alone. At every later transition replace the empty lifted set with e_i; all other lifted sets are left alone. The marker e_i is not in the ordinary powerset at that transition (it contains either a positive numeral absent from P1 or ∅ absent from subsequent tiers). The replacement is an internal bijection on the indicated extensions. Pure Replacement and Separation suffice for these images. Consequently h_(i+1) preserves the intended typed membership:
x∈y ↔ E_i(h_i(x),h_(i+1)(y)).

Disjointness: every element of P0 contains ∅ and has exactly two distinct members, the other member being a double singleton with no ∅ as member. No singleton belongs to P0. P1 contains ∅, but no positive finite numeral, because every positive numeral contains ∅ and ∅∉P0. P2 and all later tiers omit ∅. A positive marker cannot be an ordinary subset of any tier: it contains ∅, and in the exceptional case P1 it also contains a positive numeral. Distinct markers are distinct since the positive numerals are distinct. No positive marker belongs to P0 because its nonzero member contains ∅, whereas the nonzero member of a base doubleton does not. P0 and P1 are disjoint by ∅∉P0; P0 and P2 are disjoint because the double singleton member of any base doubleton is not in P1 (its singleton member is not in P0). P0 is disjoint from higher ordinary subsets because ∅ is absent from their preceding tiers. Finally, two ordinary nonempty subsets belonging to different positive tiers could coincide only if some member belonged to both predecessor tiers. Induction on the larger tier index excludes this. Thus every pair of tiers is disjoint.

Transport s_i along the h_i: F_i=h_(i+1)∘s_i∘h_i^{-1}. Disjointness lets us take the union of these functions externally, and extend by the identity off all tiers. The resulting total F satisfies the exact range, injectivity, surjectivity and coherence axioms. No internal set graph for F is asserted. This is the relative model construction.

## NF interpretation, valid in every model of the exact target

Domain: P0. Equality: ambient equality. Membership: x R y iff x∈F(y) and F(y)≠e_0. The marker e_0=∅ has no members so the exclusion is redundant at this first stage. By bijectivity there is a unique preimage of e_0; it is exactly the NF-empty set.

Extensionality follows from ambient extensionality, since every F(y) is a subset of P0, and from injectivity of F there. Each adjacent pair of stages similarly represents every subset exactly once (the empty subset via its marker).

For any stratified formula, choose an integer type assignment and shift all types upwards by a common sufficiently large integer to make every type nonnegative, including bound variables. Send a variable at type i to its image under i iterations of F. Replace a membership atom from type i to type i+1 by E_i; replace equality by ambient equality, preserve Boolean operations, and relativize each quantifier to its assigned tier. Induction on the formula, using coherence and the bijective transports, proves equivalence with the original formula in the collapsed structure. The translated formula contains no F, only ambient membership, equality, and set parameters (including the tiers and markers).

Apply pure Separation on the tier of the comprehension variable. Its extension is represented by an element of the next tier, with the corresponding empty representative when the extension is empty. Transport that representative back to P0 using the external bijections. This witnesses the full stratified comprehension scheme of NF, including the case of the contradictory formula x≠x.

## Formal endpoints and checking

- `Marked.Exact.Theory` is a literal mathlib first-order theory.
- `Marked.Exact.boffa_to_marked` is its relative satisfiability theorem, uniform in the rank-comparison formula.
- `Marked.Exact.interpret_model` proves extensionality and every stratified comprehension instance for the explicitly defined collapsed relation in every exact target model.
- `Marked.Exact.interpreted_empty` proves existence and uniqueness of the interpreted empty set.
- `Marked.Exact.marked_to_NF` proves satisfiability of the pure first-order NF theory.
- `Marked.Rank.final` instantiates the ordinary rank formula and proves both satisfiability conclusions from Boffa-ZF satisfiability as the sole premise.

Relative syntactic consistency follows by the ordinary first-order soundness and completeness theorem. The formal endpoints are semantic satisfiability implications, not a mechanized proof calculus and Gödel-numbered Con predicate. Classical.choice in the Lean metatheory is not the Axiom of Choice in the object theory.

Toolchain: Lean 4.24.0, mathlib v4.24.0 (manifest pinned). To verify, obtain the mathlib cache, then run `bash scripts/verify.sh`. This checks each project module in dependency order with `--trust=0` and performs a transitive logical-axiom audit. The final allowed logical axioms are propext, Classical.choice, and Quot.sound.
