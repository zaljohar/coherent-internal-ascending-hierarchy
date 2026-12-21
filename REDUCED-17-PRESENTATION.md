# Earlier seventeen-clause reduced presentation

This is the prior logically equivalent formulation, retained for reference. The primary simplified formulation is in [README.md](README.md) and [InternalSimpleFO.lean](StrictHomogeneity/InternalSimpleFO.lean).

# Internally Indexed Coherent Ascending Power Hierarchy

**Exact language: FO(∈, =, F). Relative consistency from Boffa–ZF; direct interpretation of full NF.**

The signature has logical equality, ordinary binary membership and one total
unary external shift F. It has no constants and no auxiliary primitive
functions. The tier and genuine-empty assignments are actual internal
set-coded graphs, existentially quantified together with their index set.
The coherent shift covers every internal natural number, including
nonstandard indices.

The literal reduced theory is defined in
[InternalReducedFO.lean](StrictHomogeneity/InternalReducedFO.lean).
It is satisfiable if and only if the auxiliary-expanded theory is
satisfiable. Every model of the reduced theory interprets full NF using
its own membership and F.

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

One sentence with four shared witnesses:

$$
\exists z\exists w\exists g\exists h\;\bigwedge_{i=1}^{17} C_i(z,w,g,h).
$$

The conjunction is finite. Its exact clauses are:

| Clause | Name | Formula |
| --- | --- | --- |
| C1 | Chosen zero | ¬NE(z) |
| C2 | Inductivity | Ind_z(w) |
| C3 | Leastness | ∀a(Ind_z(a) → Sub(w,a)) |
| C4 | Successor closure | ∀n(I(n) → ∃m(I(m) ∧ Succ(n,m))) |
| C5 | Successor injectivity | ∀n,m,k((I(n) ∧ I(m) ∧ I(k) ∧ Succ(n,k) ∧ Succ(m,k)) → n = m) |
| C6 | Zero is not a successor | ∀n(I(n) → ¬Succ(n,z)) |
| C7 | Predecessor | ∀m(J(m) → ∃n(I(n) ∧ Succ(n,m))) |
| C8 | Tier graph domain | ∀t(t ∈ g → ∃n,p(I(n) ∧ Ord(t,n,p))) |
| C9 | Empty graph domain | ∀t(t ∈ h → ∃n,e(J(n) ∧ Ord(t,n,e))) |
| C10 | Tier evaluation | ∀n(I(n) → ∃!p P_g(n,p)) |
| C11 | Empty evaluation | ∀n(J(n) → ∃!e E_h(n,e)) |
| C12 | Genuine emptiness | ∀n,e((J(n) ∧ E_h(n,e)) → ¬NE(e)) |
| C13 | Distinct empties | ∀n,m,e((J(n) ∧ J(m) ∧ E_h(n,e) ∧ E_h(m,e)) → n = m) |
| C14 | Disjoint tiers | ∀n,m,p,q,x((I(n) ∧ I(m) ∧ P_g(n,p) ∧ P_g(m,q) ∧ x ∈ p ∧ x ∈ q) → n = m) |
| C15 | Successor power and shift | ∀n,m,p,q,e(T(n,m,p,q,e) → B(p,q,e)), defined below |
| C16 | Outside fixed | ∀x(¬∃n,p(I(n) ∧ P_g(n,p) ∧ x ∈ p) → F(x) = x) |
| C17 | Empty shift | ∀n,m,e,d((J(n) ∧ J(m) ∧ Succ(n,m) ∧ E_h(n,e) ∧ E_h(m,d)) → F(e) = d) |

Here T(n,m,p,q,e) abbreviates
I(n) ∧ I(m) ∧ Succ(n,m) ∧ P_g(n,p) ∧ P_g(m,q) ∧ E_h(m,e).
The formula B(p,q,e) is the conjunction of six formulas:

- **Exact successor power:** ∀y(y ∈ q ↔ ((NE(y) ∧ Sub(y,p)) ∨ y = e)).
- **Range:** ∀x(x ∈ p → F(x) ∈ q).
- **Injectivity:** ∀x,y((x ∈ p ∧ y ∈ p ∧ F(x) = F(y)) → x = y).
- **Surjectivity:** ∀y(y ∈ q → ∃x(x ∈ p ∧ F(x) = y)).
- **Direct-image coherence:** ∀y(y ∈ q → ∀u(u ∈ F(y) ↔ ∃x(x ∈ y ∧ F(x) = u))).
- **Tier shift:** F(p) = q.

Coherence is imposed on successor-tier objects, not on the entire
universe; the graph of F need not be a set.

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

All the following are in StrictHomogeneity.RealEmpty.InternalReduced:

| Declaration | Result |
| --- | --- |
| only_unary_function | No constants or additional-arity functions |
| eval_hierarchy | Literal sentence has the stated semantic clauses |
| boffa_to_reduced | Boffa–ZF satisfiability implies reduced theory satisfiability |
| reduced_interprets_NF | Interpret NF in every reduced model using actual ∈ and F |
| reduced_to_internal_exact | Model expansion |
| internal_exact_to_reduced | Model reduction |
| satisfiable_iff | Equivalence of satisfiability of the two formulations |
| reduced_to_NF | Reduced theory implies NF satisfiability |
| end_to_end | Both reduced hierarchy and full NF satisfiability from Boffa–ZF |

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
baseline full check, checks of the reduced-language and rank-semantics
modules, aggregate import, and a 124-declaration endpoint audit.
The new rank module and final audit were freshly kernel-checked;
the unchanged baseline is retained. To run all 85 modules:

```bash
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.DirectLimit Mathlib.Tactic
bash scripts/verify.sh
```

The workflow runs these checks and uploads verification evidence.

The revised paper and TeX source are in [paper/](paper/).
[EXPANDED-PRESENTATION.md](EXPANDED-PRESENTATION.md) describes the auxiliary
proof layer, not the public target signature. Earlier historical
documentation is preserved in [README-legacy.md](README-legacy.md).
