# Internally Indexed Coherent Ascending Power Hierarchy: transitive exclusion

**Current result:** relative consistency of the corrected theory, including transitive membership exclusion at every internal natural index and a unique genuine empty set outside the tiers in addition to distinct tier urelements.

The exact revised theory and its satisfiability proof are in
[InternalTCConsistency.lean](StrictHomogeneity/InternalTCConsistency.lean).
The main endpoint is `InternalTCConsistency.boffa_to_revised`;
`InternalTCConsistency.boffa_to_revised_hierarchy` additionally returns a
hierarchy witness with an NF interpretation in the very same model.
See [TC-CONSISTENCY.md](TC-CONSISTENCY.md) for the construction and
[verification/TC-CONSISTENCY-VERIFICATION.md](verification/TC-CONSISTENCY-VERIFICATION.md)
for the verification scope.

The earlier inconsistent proposal exhausted *all* memberless objects by
positive-tier urelements; its negative result remains in
`InternalTCObstruction.lean`. The current theory permits the genuine empty
set outside every tier. All other transition clauses and Foundation are
retained, with nonempty extensionality. The signature remains FO(∈, =, F).

The paper and TeX under `paper/` are historical, describing the preceding
theory and the obstruction, not the new positive proof. The remainder of
this README documents the preceding simplified theory (which is also
retained and verified).

---

# Internally Indexed Coherent Ascending Power Hierarchy

**Exact language: FO(∈, =, F). Relative consistency from Boffa–ZF; direct interpretation of full NF.**

The signature has logical equality, ordinary binary membership and one total
unary external shift F. It has no constants and no auxiliary primitive
functions. The tier and genuine-empty assignments are actual internal
set-coded graphs, existentially quantified together with their index set.
The coherent shift covers every internal natural number, including
nonstandard indices.

The primary theory is defined in
[InternalSimpleFO.lean](StrictHomogeneity/InternalSimpleFO.lean).
It has exactly the same models as the earlier
[seventeen-clause theory](REDUCED-17-PRESENTATION.md) defined in
[InternalReducedFO.lean](StrictHomogeneity/InternalReducedFO.lean).
The equivalence keeps the carrier, membership, shift, and existential
witnesses unchanged. Every model interprets full NF using its own
membership and F with a chosen initial-tier parameter.

## Source and main theorem

Boffa–ZF is ordinary ZF in the pure membership/equality language, with a
total bijective membership automorphism j and a Scott-cardinal shift:
for some Scott cardinal κ and representative a ∈ κ, j(κ) is the Scott
cardinal of the powerset of a. Scott cardinals are sets of equinumerous
sets of least rank; equinumerosity is witnessed by an internal set-coded
bijection. Separation and Replacement do not include j.

$$
\operatorname{Con}(\mathsf{Boffa\text{-}ZF})
\Longrightarrow \operatorname{Con}(\mathsf H_F)
\Longrightarrow \operatorname{Con}(\mathsf{NF}).
$$

The Lean endpoints prove first-order satisfiability implications.
Ordinary completeness yields the relative consistency statements;
there is no claim of an arithmetization in a specified weak metatheory.

## Exact axioms in FO(∈,=,F)

### Formula abbreviations

The letters z,w,g,h are variables, never primitive constants. They will
denote a chosen zero, its least inductive set, the tier graph and the
empty-object graph. All of the following are formulas, not new symbols.

- NE(x): ∃t(t ∈ x).
- Sub(x,y): ∀t(t ∈ x → t ∈ y).
- Succ(x,y): ∀t(t ∈ y ↔ (t ∈ x ∨ t = x)).
- Ind_z(a): z ∈ a ∧ ∀x(x ∈ a → ∃y(y ∈ a ∧ Succ(x,y))).
- Pair(t,x,y): ∀u(u ∈ t ↔ (u = x ∨ u = y)).
- Ord(t,x,y): ∃a∃b(Pair(a,x,x) ∧ Pair(b,x,y) ∧ Pair(t,a,b)).
- Edge(k,x,y): ∃t(Ord(t,x,y) ∧ t ∈ k).
- I(n): n ∈ w.
- J(n): I(n) ∧ n ≠ z.
- P_g(n,p): Edge(g,n,p).
- E_h(n,e): Edge(h,n,e).

Unique existence ∃!y φ(y) abbreviates
∃y(φ(y) ∧ ∀v(φ(v) → v = y)), with v fresh.
Multiple quantified variables denote nested quantifiers.

### Ambient axioms

1. **Nonempty Extensionality.** ∀x∀y((NE(x) ∧ ∀t(t ∈ x ↔ t ∈ y)) → x = y).
2. **Empty Object.** ∃x ¬NE(x).
3. **Pairing.** ∀x∀y∃a∀t(t ∈ a ↔ (t = x ∨ t = y)).
4. **Union.** ∀a∃c∀t(t ∈ c ↔ ∃x(x ∈ a ∧ t ∈ x)).
5. **Power Set.** ∀a∃c∀t(t ∈ c ↔ Sub(t,a)). Includes all empty objects.
6. **Infinity.** ∃a(∃e(¬NE(e) ∧ e ∈ a) ∧ ∀x(x ∈ a → ∃y(y ∈ a ∧ Succ(x,y)))).
7. **Foundation.** ∀a(NE(a) → ∃y(y ∈ a ∧ ∀t(t ∈ y → t ∉ a))).
8. **Separation schema.** For each pure FO(∈,=) formula φ(x,p̄):
   ∀p̄∀a∃c∀x(x ∈ c ↔ (x ∈ a ∧ φ(x,p̄))).
9. **Replacement schema.** For each pure FO(∈,=) formula ψ(x,y,p̄):
   ∀p̄∀a((∀x(x ∈ a → ∃!y ψ(x,y,p̄))) → ∃c∀y(y ∈ c ↔ ∃x(x ∈ a ∧ ψ(x,y,p̄)))).

Parameter tuples are finite, c is fresh. No F-Separation,
F-Replacement or Choice axiom is assumed.

### Axiom 10. Internally indexed coherent hierarchy

One finite sentence with four shared witnesses:

$$
\exists z\exists w\exists g\exists h\;\bigwedge_{i=1}^{10} S_i(z,w,g,h).
$$

Use the guard
T(n,m,p,q,e) = I(n) ∧ I(m) ∧ Succ(n,m) ∧ P_g(n,p) ∧ P_g(m,q) ∧ E_h(m,e).
Each guarded clause is universally quantified over all five guard variables.

| Clause | Name | Formula |
| --- | --- | --- |
| S1 | Tier indexing | ¬NE(z) ∧ Ind_z(w) ∧ ∀a(Ind_z(a) → Sub(w,a)); ∀t(t ∈ g → ∃n,p(I(n) ∧ Ord(t,n,p))); ∀n(I(n) → ∃!p P_g(n,p)) |
| S2 | Empty-object indexing | ∀t(t ∈ h → ∃n,e(J(n) ∧ Ord(t,n,e))); ∀n(J(n) → ∃!e E_h(n,e)) |
| S3 | Genuine emptiness | ∀n,e((J(n) ∧ E_h(n,e)) → ¬NE(e)) |
| S4 | Distinct empties | ∀n,m,e((J(n) ∧ J(m) ∧ E_h(n,e) ∧ E_h(m,e)) → n = m) |
| S5 | Successor powers | Under T: ∀y(y ∈ q ↔ ((NE(y) ∧ Sub(y,p)) ∨ y = e)) |
| S6 | Disjointness | ∀n,m,p,q,x((I(n) ∧ I(m) ∧ P_g(n,p) ∧ P_g(m,q) ∧ x ∈ p ∧ x ∈ q) → n = m) |
| S7 | Forward shift | Under T: ∀x(x ∈ p → F(x) ∈ q) |
| S8 | Surjectivity | Under T: ∀y(y ∈ q → ∃x(x ∈ p ∧ F(x) = y)) |
| S9 | Adjacent membership preservation | Under T: ∀x,y((x ∈ p ∧ y ∈ q) → (x ∈ y ↔ F(x) ∈ F(y))) |
| S10 | Outside identity | ∀x(¬∃n,p(I(n) ∧ P_g(n,p) ∧ x ∈ p) → F(x) = x) |

The four guarded consequents are conjoined under one guard in the Lean
sentence. The apparent evaluations P(n), e(n), and n+1 are unique
relational values, not primitive terms.

### Derived laws (not independent axioms)

- Successor closure, injectivity, zero exclusion, and predecessor
  existence follow from least inductivity, nonempty extensionality,
  pure Separation, Pairing and Foundation.
- Tier injectivity follows by using singleton predicates at the next tier.
- Direct-image coherence on every successor tier follows from forward
  shift, surjectivity, the power law and adjacent membership preservation.
- F(P(n)) = P(n+1) follows from direct-image coherence, surjectivity
  and nonempty extensionality.
- F(e(n)) = e(n+1) for positive n follows from coherence and uniqueness
  of the empty object in the successor tier.

The reverse implication uses the earlier direct-image and injectivity
laws to prove adjacent membership preservation. No additional assumption
is used. Coherence is not postulated on base-tier objects or on the
entire carrier; the graph of F need not be a set.

## Derived evaluations and construction

Once witnesses are fixed, nonempty extensionality makes successors and
pairs unique. The unique tier P(n) is determined by P_g(n,p), and the
unique designated empty for each nonzero natural n by E_h(n,e).
Writing s(n) for the unique successor and d(n) for the empty at s(n)
is auxiliary notation only. The graphs are exact by domain and total
unique evaluation. Every reduced model expands to the auxiliary
language without altering membership or F, and every expanded model
reduces to a model of the literal target.

See [INTERNAL-INDEX-PROOF.md](INTERNAL-INDEX-PROOF.md) for the actual
construction: uniform all-index ambiguity from the Scott shift, recoding
genuine empties and internal graphs, countable saturation and the
covering chain, elementary restriction, and the global coherent shift.

On the members of the tier at the witnessed zero, interpret NF by
x ∈_NF y iff x ∈ F(y). Finite type-raising translates stratified
formulas to pure typed predication. Separation and the exact successor
power law realize their extensions; the unique designated empty yields
the NF empty set and full extensionality.

## Kernel-verified endpoints

The primary declarations are in StrictHomogeneity.RealEmpty.InternalSimple:

| Declaration | Result |
| --- | --- |
| eval_hierarchy | Literal sentence evaluates to the specified clauses |
| complete_core | Derive every earlier axiom from the simpler clauses |
| simplify_core | Derive simpler clauses from the earlier axioms |
| models_iff | Same models in the identical first-order language |
| satisfiable_iff | Equivalent satisfiability |
| boffa_to_simple | Boffa–ZF implies simplified theory satisfiability |
| interprets_NF | Direct interpretation of full NF in each simplified model |
| simple_to_NF | Simplified theory implies NF satisfiability |
| end_to_end | Both simplified hierarchy and NF from Boffa–ZF |

The earlier InternalReducedFO endpoints and rank-semantics endpoints
remain unchanged and independently audited. The common signature is
checked by InternalReduced.only_unary_function.

## Ordinary rank semantics

The existing source formula `Marked.Rank.rankCmp` is unchanged.
[`RankSemantics.lean`](StrictHomogeneity/RankSemantics.lean) verifies
its ordinary rank interpretation in arbitrary models of the **exact pure
ZF** axioms, without assuming external well-foundedness or adding rank
existence as a hypothesis.

| Declaration in `StrictHomogeneity.Marked.Rank` | Meaning |
| --- | --- |
| `rankCmp_eval` | Literal syntax evaluates to separation by an internal cumulative level |
| `level_exists_unique_of_ZF` | Cumulative level exists uniquely at every internal ordinal |
| `rank_exists_unique_of_ZF` | Each object has a unique ordinary cumulative rank |
| `rankCmp_ordinary_of_ZF` | Literal comparator iff the rank of x belongs to the rank of y |

Here ordinary rank is defined independently of the comparator: the least
ordinal r such that x is a subset of the cumulative level V_r.
See [RANK-VERIFICATION.md](verification/RANK-VERIFICATION.md).
The NF interpretation from an arbitrary target model is parameterized by
a chosen initial-tier object, not claimed to be parameter-free.

## Reproducibility

Lean 4.24.0, mathlib v4.24.0. The verification directory contains the
baseline full check, checks of the reduced-language, rank-semantics,
and simplified-axiom modules, aggregate import, and a 148-declaration
endpoint audit. The simplified module was previously checked; the new obstruction module, aggregate import and final audit were freshly
kernel-checked; the unchanged baseline is retained. To run all 87 modules:

```bash
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.DirectLimit Mathlib.Tactic
bash scripts/verify.sh
```

The workflow runs these checks and uploads verification evidence.

The revised paper and TeX source are in [paper/](paper/).
[EXPANDED-PRESENTATION.md](EXPANDED-PRESENTATION.md) describes the auxiliary
proof layer, not the public target signature. Earlier historical
documentation is preserved in [README-legacy.md](README-legacy.md).
