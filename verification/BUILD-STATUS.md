# Latest revision: corrected transitive exclusion

See [TC-CONSISTENCY-VERIFICATION.md](TC-CONSISTENCY-VERIFICATION.md). The records below describe preceding revisions.

# Current revision

See [TC-OBSTRUCTION-VERIFICATION.md](TC-OBSTRUCTION-VERIFICATION.md) for the latest successful 148-declaration audit and the **negative** result for the proposed stronger theory. The following is the historical preceding revision.

# Simplified axiomatization — 2026-12-21

The new module StrictHomogeneity/InternalSimpleFO.lean proves
model-by-model equivalence with the original seventeen-clause theory.

The actual language is InternalReduced.L = ExactFO.lang Empty; only
membership, equality and the total unary shift F are primitive.
No F-Separation or F-Replacement is assumed. The hierarchy axiom is
a single finite sentence with shared existential witnesses. Its
guarded transition contains power, range, surjectivity and adjacent
preservation; the four conjuncts correspond to S5 and S7–S9 of the
manuscript. Other clauses encode the chosen least inductive set,
set-coded graphs, genuine distinct empties, disjointness and outside
identity.

Fresh checks with Lean 4.24.0/mathlib v4.24.0:
- lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity/InternalSimpleFO.olean StrictHomogeneity/InternalSimpleFO.lean
- lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity.olean StrictHomogeneity.lean
- lake env lean --trust=0 FinalAudit.lean
- python3 scripts/audit.py

All succeeded. FinalAudit.log and audit-summary.txt record 141 passing
declarations (17 new). Only propext, Classical.choice, Quot.sound
or subsets of them occur; no custom axioms or sorryAx.

Primary theorem: InternalSimple.models_iff, equality of model classes
on the same signature, not merely equivalence of satisfiability.
The semantic conversions preserve the identical witnesses and shift.
InternalSimple.end_to_end proves the Boffa–ZF relative satisfiability
result for the simplified theory and full NF. All preceding modules
and rank results are unchanged. Baseline evidence is retained;
there has not been a new clean rebuild of all 85 preceding modules.
The updated workflow checks all 86 modules via scripts/verify.sh.
