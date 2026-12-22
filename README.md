# Internally indexed coherent ascending hierarchy with urelements

## Language and conventions

The first-order language has equality, one binary relation `∈`, one unary
predicate `Set`, and one total unary function `F`. All quantifiers range over
objects. Only `∈, =, Set` occur in the ambient Separation and Replacement
schemata. In particular, F is not an internal set-coded function.

Write NE(x) for ∃u (u ∈ x), and x ⊆ y for ∀u (u ∈ x → u ∈ y). The latter
is the raw membership-subset relation, with no sethood condition; the
ambient power convention is the one used in the preceding TC theory.
Write Succ(i,j) for ∀u (u ∈ j ↔ (u ∈ i ∨ u=i)).
The symbol ∅ denotes the unique memberless set, not an arbitrary
memberless object. A set a is inductive if ∅ ∈ a and every element i of a
has a successor j in a. Define ω to be the least inductive set and
ω⁺ = {n ∈ ω : n ≠ ∅}. These are definitions, not new primitive symbols.

A set-coded graph g with domain D is a set all of whose members are
Kuratowski ordered pairs ⟨n,p⟩={{n},{n,p}} with n ∈ D, and for every
n ∈ D exactly one p satisfies ⟨n,p⟩ ∈ g. Function-value notation g(n)=p
abbreviates this graph relation. The function graphs e and P are existentially
quantified together in the hierarchy sentence; their names are not symbols of
the language. Every use of function-value notation below is eliminable by
quantification over the unique values.

Define Trans(t) as ∀a∀b ((a∈t ∧ b∈a) → b∈t). Write y ∈ Tc(x) for
∀t ((Trans(t) ∧ x⊆t) → y∈t), the strict transitive-closure membership
relation. In the presence of a least transitive set containing all members
of x, it is exactly membership in that set; it does not include x
reflexively. Define H(x) as ∃n∈ω (x∈P(n)), and H⁺(x) as
∃n∈ω⁺ (x∈P(n)).

## Axioms

### Ambient axioms

1. **Set extensionality.** ∀x∀y ((Set(x) ∧ Set(y) ∧ ∀u(u∈x ↔ u∈y)) → x=y).
2. **Nonempty objects are sets.** ∀x (NE(x) → Set(x)).
3. **Empty set.** ∃z (Set(z) ∧ ¬NE(z)). Uniqueness follows from axiom 1.
4. **Pairing.** ∀a∀b∃c (Set(c) ∧ ∀x(x∈c ↔ (x=a ∨ x=b))).
5. **Union.** ∀a∃b (Set(b) ∧ ∀x(x∈b ↔ ∃y(y∈a ∧ x∈y))).
6. **Power set (raw membership-subset convention).** ∀a∃b (Set(b) ∧
   ∀x(x∈b ↔ x⊆a)). Alternatively a set-only power is obtained by
   separating the sets from b.
7. **Infinity.** There is a set inductive over ∅.
8. **Foundation.** ∀a (NE(a) → ∃b(b∈a ∧ ∀x(x∈b → x∉a))).
9. **Separation schema.** For each formula φ(x,v) in the language
   (∈,=,Set), with finite tuple of parameters v, universally close
   ∀a∃b (Set(b) ∧ ∀x(x∈b ↔ (x∈a ∧ φ(x,v)))).
10. **Replacement schema.** For each formula φ(x,y,v) in the same
    language, universally close
    ∀a ((∀x∈a ∃!y φ(x,y,v)) →
    ∃b (Set(b) ∧ ∀y(y∈b ↔ ∃x(x∈a ∧ φ(x,y,v)))).

### Hierarchy axioms

The following seven clauses hold jointly for two internally existing
set-coded functions e and P.

11. **Distinct empty markers.** e has domain ω⁺;
    ∀n∈ω⁺ ¬NE(e(n)); ∀n,m∈ω⁺ (e(n)=e(m) → n=m).
12. **Exhaustion of urelements.** ∀x (¬Set(x) → ∃n∈ω⁺ x=e(n)).
13. **Ascending successor powers.** P has domain ω; for every n∈ω,
    ∀x (x∈P(n+1) ↔ ((NE(x) ∧ x⊆P(n)) ∨ x=e(n+1))).
14. **Global injectivity and tierwise surjectivity.** F is injective on
    the entire universe, and every object in a successor tier has a preimage
    in the preceding tier:

    $$
    \forall x\,\forall y\;(F(x)=F(y)\rightarrow x=y),
    $$

    $$
    \forall n\in\omega\;\forall y\in P(n+1)\;
    \exists x\in P(n)\;(F(x)=y).
    $$

    No forward-range condition or global surjectivity is postulated.

15. **Outside identity.** ∀x (¬H(x) → F(x)=x).
16. **Positive-tier coherence.** ∀x (H⁺(x) →
    ∀u (u∈F(x) ↔ ∃v(v∈x ∧ F(v)=u))).
    This is the precise meaning of F(x)=F[x], without an assumption
    that F is a set or that Replacement applies to it.
17. **Transitive exclusion.** ∀n∈ω ∀x∀y
    ((x∈P(n) ∧ y∈Tc(x)) → y∉P(n)).
    The conclusion is y∉P(n), not merely y∉x.

The Lean normalization uses the original pure finite ambient sentences for
empty, pair, union, power, infinity and foundation; the sethood of a
nonempty output follows from axiom 2 and every empty output can be replaced
by ∅. The designated ∅ and least inductive set are explicitly bound in the
single hierarchy sentence with their defining conditions. In particular
the Infinity condition is over the designated empty set, not an arbitrary
memberless object. The two schemata explicitly require a set output and
range over a recursive pure-formula grammar including Set, excluding F.

## Derived facts and equivalence

**Derived pairwise disjointness.** This does not use any axiom about F.
First, any object of P(0) is propagated along the hierarchy by successive
singletons, using internal induction on an explicitly pure membership
formula. If that object also belonged to a positive tier, its strict
descendant occurrence in that tier would contradict transitive exclusion.
For arbitrary tiers, induct on the first index n with the second index m
universally quantified in the induction formula. For two positive tiers,
a common nonempty object has a member in both predecessor tiers, so
the induction hypothesis makes the predecessors equal, and uniqueness
of their successor makes the indices equal. A common memberless object
is both designated markers, so marker injectivity makes the indices equal.
The case of the initial tier was proved separately. This covers all
internal naturals, standard or nonstandard, and uses no induction with F.

**Equivalence of Axiom 14.** Let x∈P(n). Global injectivity and outside
identity force F(x) to be hierarchical: if F(x) were outside, it would be
fixed by F and injectivity would imply F(x)=x. Choose m with F(x)∈P(m).
The singleton {x} lies in P(n+1); coherence gives F({x})={F(x)}∈P(m+1).
Tierwise surjectivity supplies a preimage of {F(x)} in P(m), and global
injectivity identifies that preimage with {x}. By derived disjointness,
m=n+1. Thus the former forward-range law follows, and the former
tierwise injectivity and surjectivity hold. Conversely, under the
previous tierwise bijectivity axiom, two hierarchical objects with equal
images must come from the same tier: their images belong to successor
tiers, which are disjoint, and successor is injective on the internal
naturals by Foundation. Tierwise injectivity then identifies the objects.
An outside object cannot share an image with a hierarchical object,
and two outside objects are fixed. Hence global injectivity follows.

* ∅ is outside every P(n); the marker e(n) is not a set, for all n∈ω⁺.
* The urelements are exactly the range of e, hence e is bijective onto
  the urelements.
* Distinct tiers are pairwise disjoint, proved for all internal indices.
* No separate tier-disjointness, nonset-marker or empty-set exclusion
  axiom is assumed here.
* A model of the earlier `InternalTCConsistency.Theory` expands on the
  same carrier, with the same membership and F, by defining
  Set(x) iff NE(x) or x=z, for its designated genuine empty object z.
* Conversely, forgetting Set in any model of the present theory yields a
  model of that exact previous theory. Its pure membership Separation
  and Replacement instances follow from the new schemata.
* The conversion of Set-formulas to membership formulas substitutes
  NE(x) ∨ x=z capture-freely with z as an additional parameter.

The key lemma uses Foundation and internal induction: any base object's
memberless descendant must be z, since a marker descendant would propagate
by singletons to its own tier and violate transitive exclusion. Surjectivity
onto the first marker and a singleton shows that the base has two distinct
objects, so one differs from z. This gives strict z-descendance in the
base, and propagates strictly to each positive tier, proving z cannot belong
to any tier. Tierwise injectivity follows from preservation of membership
into singletons; direct-image coherence follows using the two successive
tier maps. Conversely direct-image coherence and injectivity give adjacent
membership preservation.

## Lean verification

The current literal first-order theory is
`StrictHomogeneity.RealEmpty.InternalSetGlobal.Theory`
in `StrictHomogeneity/InternalSetGlobal.lean`. Its hierarchy sentence
uses unrestricted global injectivity and restricted tierwise surjectivity
instead of the compact unique-existence clause. All other axioms are
unchanged. The old theory modules are retained for comparison.

Main theorems (in the namespace `InternalSetGlobal`):

- `base_disjoint`: base tier disjoint from every positive tier.
- `tier_disjoint`: pairwise disjointness over all internal indices, in
  the shift-free PowerCore fragment, using pure membership induction.
- `global_forward`: forward range derived from the revised axioms.
- `direct_global_injective`: global injectivity derived from the former
  tierwise bijectivity presentation.
- `eval_global_hierarchy`: semantics of the exact new FO sentence.
- `models_iff`, `compact_models_iff`: model-by-model equivalence with
  both earlier Set-predicate theories on the identical structure.
- `model_tier_disjoint`: disjointness in every model of the new literal theory.
- `global_classification`: retained emptiness and urelement classification.
- `satisfiable_iff`, `compact_satisfiable_iff`, `tc_satisfiable_iff`:
  equivalence of satisfiability with the earlier theories.
- `boffa_to_global`: satisfiability of Boffa-ZF implies satisfiability
  of the new literal theory via the previous consistency proof.

Lean 4.24.0, mathlib v4.24.0. See
`verification/InternalSetGlobal.log` and
`verification/SET-GLOBAL-VERIFICATION.md`. The new module, extended
aggregate and endpoint audit are checked with `--trust=0`. The inherited
verification workflow includes them. The syntactic consistency corollary
uses ordinary first-order soundness and completeness. This is not a new
proof that every arbitrary model of the weakened TC theory interprets NF.
