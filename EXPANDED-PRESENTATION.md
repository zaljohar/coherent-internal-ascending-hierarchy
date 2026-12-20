# Auxiliary expanded presentation — Internally Indexed Coherent Ascending Power Hierarchy
The current literal reduced target is FO(∈,=,F); see [README.md](README.md). This file documents the auxiliary expanded proof layer.


**Relative consistency from Boffa–ZF and an interpretation of full New Foundations (NF).**

This Lean development constructs an ascending hierarchy indexed by **every natural number of the ambient model**, including nonstandard naturals. Each successor tier contains all nonempty subsets of its predecessor and precisely one distinguished, genuinely empty object. The tiers are pairwise disjoint. A single total external function shifts every tier bijectively to its successor and preserves membership by direct image.

The indexing is internal: the tier and empty-object assignments have actual set-coded graphs. There is no infinite collection of tier constants in the target signature.

## Main theorem

In ordinary first-order metatheory,

\[
\operatorname{Con}(\mathsf{Boffa\text{-}ZF})
\Longrightarrow \operatorname{Con}(\mathsf H)
\Longrightarrow \operatorname{Con}(\mathsf{NF}).
\]

Here H is the exact internally indexed theory defined in
[`InternalExactFO.lean`](StrictHomogeneity/InternalExactFO.lean).
Lean proves the corresponding implications of first-order satisfiability.
The second implication is obtained by a direct interpretation in **every**
model of H, not merely in the particular model constructed from Boffa–ZF.

### Source theory

Boffa–ZF consists of ordinary ZF in the pure membership/equality language,
with a total external unary function j satisfying bijectivity and
membership preservation in both directions, and the Scott-cardinal shift:

\[
\exists\kappa\,\exists a\,
(a\in\kappa\land\kappa=\operatorname{Sc}(a)
\land j(\kappa)=\operatorname{Sc}(\mathcal P(a))).
\]

Here Sc(a) is the Scott cardinal of a: the set of all sets equinumerous
with a of least possible rank. Equinumerosity uses an internal set-coded
bijection; rank comparison uses the ordinary cumulative hierarchy.
Separation and Replacement in the source are restricted to the pure
membership/equality language (no j). See
[`ExactBoffa.lean`](StrictHomogeneity/ExactBoffa.lean) and
[`MarkedRank.lean`](StrictHomogeneity/MarkedRank.lean).

## Exact first-order language of H

The signature is finite:

| Primitive | Meaning |
| --- | --- |
| = | Logical equality |
| ∈ | Binary ambient membership relation |
| 0 | A chosen empty object |
| ω | The least inductive set relative to 0 |
| G_P | The internal graph of the tier assignment |
| G_e | The internal graph of the designated empty-object assignment |
| s | Total unary function, successor on ω |
| P | Total unary function, tier evaluation on ω |
| d | Total unary function, designated empty of the successor tier on ω |
| F | Total external unary coherent shift |
| b | Total binary unordered pairing function |

For n ∈ ω, the object d(n) is the distinguished empty in P(s(n)); the graph
G_e records it at index s(n). The functions s, P and d are constrained on
ω; the constructed model chooses identity values outside ω. F is not
required to have an internal set-coded graph.

### Abbreviations

These are not further primitive symbols:

- NE(x) means `∃z (z ∈ x)`.
- Sub(x,y) means `∀z (z ∈ x → z ∈ y)`.
- I(n) means `n ∈ ω`.
- Succ(x,y) means `∀z (z ∈ y ↔ (z ∈ x ∨ z = x))`.
- Ind(a) means `0 ∈ a ∧ ∀x (x ∈ a → ∃y (y ∈ a ∧ Succ(x,y)))`.
- Pair(x,y) means the ordered-pair term `b(b(x,x), b(x,y))` (Kuratowski).
- Restricted quantifiers `∀n ∈ ω` and `∃n ∈ ω` expand respectively
  using implication from I(n) and conjunction with I(n); multiple
  restricted quantifiers are nested.
- `∃!y φ(y)` abbreviates `∃y (φ(y) ∧ ∀z (φ(z) → z = y))`, with z fresh.
  The tuple p̄ denotes any fixed finite list of parameter variables.

## Exact axioms

All axioms below are finite first-order sentences or explicitly noted
first-order schemata. The numbering follows the accompanying mathematical
exposition; the Lean constructors are in `InternalExactFO.lean` and
the pure ambient axiom family in `EmptyExact.lean`.

### Ambient theory

1. **Nonempty Extensionality.** Objects with the same nonempty extension are equal.

   `∀x ∀y ((NE(x) ∧ ∀z (z ∈ x ↔ z ∈ y)) → x = y)`.

2. **Empty Object.** An object with no members exists.

   `∃x ¬NE(x)`.

3. **Pairing.** Any two objects form an unordered pair.

   `∀x ∀y ∃a ∀z (z ∈ a ↔ (z = x ∨ z = y))`.

4. **Union.** The members of members of an object form a set.

   `∀a ∃c ∀z (z ∈ c ↔ ∃x (x ∈ a ∧ z ∈ x))`.

5. **Power Set.** Every set has a set of all its subsets, including every empty object.

   `∀a ∃c ∀z (z ∈ c ↔ Sub(z,a))`.

6. **Infinity.** Some set contains an empty object and is closed under successor.

   `∃a (∃e (¬NE(e) ∧ e ∈ a) ∧ ∀x (x ∈ a → ∃y (y ∈ a ∧ Succ(x,y))))`.

7. **Foundation.** Every nonempty set has a member disjoint from it.

   `∀a (NE(a) → ∃y (y ∈ a ∧ ∀z (z ∈ y → z ∉ a)))`.

8. **Separation schema.** For every formula φ(x,p̄) of FO(∈,=):

   `∀p̄ ∀a ∃c ∀x (x ∈ c ↔ (x ∈ a ∧ φ(x,p̄)))`.

9. **Replacement schema.** For every formula ψ(x,y,p̄) of FO(∈,=):

   `∀p̄ ∀a ((∀x (x ∈ a → ∃!y ψ(x,y,p̄))) → ∃c ∀y (y ∈ c ↔ ∃x (x ∈ a ∧ ψ(x,y,p̄))))`.

   In both schemata the output-set variable is fresh. Arbitrary objects
   may be supplied as parameters, but none of the additional symbols of
   H (in particular F) occurs in schema formulas. No Choice axiom is assumed.

### Internal indexing and power hierarchy

10. **Chosen Zero.** The named zero is empty.

    `¬NE(0)`.

11. **Inductive Index Set.** The named ω is inductive.

    `Ind(ω)`.

12. **Least Inductive Set.** Every inductive set contains ω.

    `∀a (Ind(a) → Sub(ω,a))`.

13. **Successor.** s maps naturals to their set-theoretic successors.

    `∀n ∈ ω (I(s(n)) ∧ Succ(n,s(n)))`.

14. **Injective Successor.**

    `∀n,m ∈ ω (s(n) = s(m) → n = m)`.

15. **Zero Is Not a Successor.**

    `∀n ∈ ω (s(n) ≠ 0)`.

16. **Predecessor.** Every nonzero natural is a successor.

    `∀n ∈ ω (n ≠ 0 → ∃m ∈ ω (s(m) = n))`.

17. **Pair Evaluation.** b evaluates unordered pairs.

    `∀x ∀y ∀z (z ∈ b(x,y) ↔ (z = x ∨ z = y))`.

18. **Tier Graph.** G_P is the actual graph of the tier assignment on ω.

    `∀z (z ∈ G_P ↔ ∃n ∈ ω (z = Pair(n,P(n))))`.

19. **Empty-Object Graph.** G_e is the actual graph of the designated empty assignment on the nonzero naturals.

    `∀z (z ∈ G_e ↔ ∃n ∈ ω (z = Pair(s(n),d(n))))`.

20. **Genuine Emptiness.** Each distinguished object has no members.

    `∀n ∈ ω ¬NE(d(n))`.

21. **Distinct Empty Objects.** Different indices designate different empties.

    `∀n,m ∈ ω (d(n) = d(m) → n = m)`.

22. **Disjoint Tiers.** Two different tiers have no common member.

    `∀n,m ∈ ω ∀x ((x ∈ P(n) ∧ x ∈ P(m)) → n = m)`.

23. **Successor Power.** Each successor tier contains exactly all nonempty
    subsets of its predecessor, together with its designated empty object.

    `∀n ∈ ω ∀y (y ∈ P(s(n)) ↔ ((NE(y) ∧ Sub(y,P(n))) ∨ y = d(n)))`.

    This is one first-order sentence quantifying over the whole internal ω.
    No special base-tier shape is required by H.

### Single external coherent shift

24. **Range.** The shift sends each tier into its successor.

    `∀n ∈ ω ∀x (x ∈ P(n) → F(x) ∈ P(s(n)))`.

25. **Injectivity.** The shift is injective on each tier.

    `∀n ∈ ω ∀x ∀y ((x ∈ P(n) ∧ y ∈ P(n) ∧ F(x) = F(y)) → x = y)`.

26. **Surjectivity.** Every member of a successor tier is an image of a member of the preceding tier.

    `∀n ∈ ω ∀y (y ∈ P(s(n)) → ∃x (x ∈ P(n) ∧ F(x) = y))`.

27. **Direct-Image Coherence.** On every successor-tier object the shift acts by direct image.

    `∀n ∈ ω ∀y (y ∈ P(s(n)) → ∀u (u ∈ F(y) ↔ ∃x (x ∈ y ∧ F(x) = u)))`.

28. **Outside Fixed.** F fixes objects outside the union of the tiers.

    `∀x (¬(∃n ∈ ω (x ∈ P(n))) → F(x) = x)`.

29. **Tier Shift.** F shifts the tier sets themselves.

    `∀n ∈ ω (F(P(n)) = P(s(n)))`.

30. **Empty Shift.** F shifts the designated empty objects.

    `∀n ∈ ω (F(d(n)) = d(s(n)))`.

Coherence is imposed on successor-tier objects, not on the entire
universe. The restrictions of F are bijections; no internal graph of F
or global bijectivity of F on the ambient universe is stipulated.

## Construction and interpretation

The complete argument is in [INTERNAL-INDEX-PROOF.md](INTERNAL-INDEX-PROOF.md).

1. **Uniform ambiguity.** The Scott shift yields an internal bijection
   between j(a) and the powerset of a representative a. Internal recursion
   and power lifting yield ambiguity of finite typed windows at every
   internal natural index.
2. **Genuine empties and tier graphs.** A definable recoding of the source
   membership provides distinct genuinely empty objects and preserves the
   stated ambient axioms. Pure internal recursion builds the disjoint
   tier sequence with exact power laws and both actual internal graph sets.
3. **Saturation and the covering chain.** A nonprincipal ultrapower of the
   Boffa–ZF source supplies countable saturation. External finite-successor
   components have countable typed languages; uniform ambiguity and
   saturation allow partial elementary matches to be extended both
   forward and backward. A diagonal scheduler and an elementary chain
   cover every index and tier member in the final hull. Elementarity
   transports the graph sets and their exact axioms.
4. **One coherent shift.** The union of the covered partial matches gives
   the required bijections on all internal indices of the final model.
   Disjointness allows their union to be a single F; it is extended by
   identity elsewhere. Adjacent membership preservation establishes
   direct-image coherence.
5. **Full NF.** On the members of P(0) define
   `x ∈_NF y ↔ x ∈ F(y)`. The successor tier contains one representative
   of every extension, including the genuinely empty one, so interpreted
   extensionality is full. Finite type-raising via F translates
   every stratified formula into pure typed predication. Pure Separation
   and the exact successor-power law realize its extension, and the
   corresponding object is pulled back to P(0). This proves every
   stratified comprehension instance. The inverse image of d(0) is
   the NF empty set.

## Formal endpoints and verification

| Declaration (prefix `StrictHomogeneity.RealEmpty.`) | Meaning |
| --- | --- |
| `boffa_to_internal_hierarchy` | Construct the actual internally indexed hierarchy |
| `InternalExact.boffa_to_internal_exact` | Satisfiability of the literal first-order target |
| `InternalExact.exact_interprets_NF` | Interpret full NF in any target model |
| `InternalExact.internal_exact_to_NF` | Target satisfiability implies NF satisfiability |
| `InternalExact.end_to_end` | Both target and NF satisfiability from Boffa–ZF satisfiability |

Primary files:
[`InternalFinalEndpoint.lean`](StrictHomogeneity/InternalFinalEndpoint.lean),
[`InternalExactFO.lean`](StrictHomogeneity/InternalExactFO.lean), and
[`InternalInterpretation.lean`](StrictHomogeneity/InternalInterpretation.lean).

The included verification records document a successful full run with
Lean 4.24.0 and mathlib v4.24.0:

- 83 modules checked at trust level zero.
- 100 audited declarations.
- Endpoint axiom dependencies limited to Lean's standard
  `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorryAx`, custom axioms, `sorry`, or `admit` in the checked project.

See [verification/build-summary.txt](verification/build-summary.txt),
[verification/audit-summary.txt](verification/audit-summary.txt), and
[GLOBAL-SHIFT-STATUS.md](GLOBAL-SHIFT-STATUS.md).

To reproduce the checks from the repository root (with elan installed):

```bash
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.DirectLimit Mathlib.Tactic
bash scripts/verify.sh
```

The GitHub Actions workflow runs the same checks and uploads the
verification logs as a workflow artifact.

The formal theorem concerns relative first-order satisfiability; ordinary
first-order completeness yields the relative consistency statement.
It does not prove the consistency of Boffa–ZF itself, or claim a separate
arithmetization in a specified weak metatheory.

For detailed historical documentation, see [README-legacy.md](README-legacy.md).
