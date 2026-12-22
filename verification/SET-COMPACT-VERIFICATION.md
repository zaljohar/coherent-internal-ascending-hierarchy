# Verification of the compact tierwise bijectivity axiom

2026-12-22. Lean 4.24.0, mathlib v4.24.0.

The new source is StrictHomogeneity/InternalSetCompact.lean. Its
CompactBijection definition is exactly the conjunction of the proposed
restricted unique-existence clauses, jointly guarded by membership in the
two consecutive tiers. The compactBijFO definition expands both uniqueness
quantifiers in literal finitary first-order syntax. The new hierarchy
sentence contains compactBijFO in place of the former range, injectivity
and surjectivity clauses. Its realization theorem eval_compact_hierarchy
connects this actual sentence to CompactCore.

The new module was compiled against the previously checked dependency
cache with:

    lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity/InternalSetCompact.olean StrictHomogeneity/InternalSetCompact.lean

Its endpoint axiom report is InternalSetCompact.log. The expanded root
import module and extended FinalAudit were checked with trust=0, and the
existing scripts/audit.py checks the endpoint allowlist and source/logs.

No new nonemptiness axiom is used: compact_tier_nonempty proves the
necessary inhabitation before applying compact_bijection_iff.
The final theory is InternalSetCompact.Theory; InternalSetSimplified.Theory
remains as the comparison theory. models_iff proves equivalence of these
actual first-order theories on the identical structure. The inherited
relative consistency endpoint is boffa_to_compact.

A fresh rebuild of every dependency and a remote GitHub Actions run
were not performed on this turn. The existing workflow is extended through
the module list and FinalAudit.lean to check the new proof on subsequent runs.
