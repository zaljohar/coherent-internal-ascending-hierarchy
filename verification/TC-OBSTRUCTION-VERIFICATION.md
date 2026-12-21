# Transitive membership exclusion and empty exhaustion — 2026-12-21

The proposed theory replaces the disjointness clause of InternalSimpleFO
by transitive membership exclusion and exhaustion of all empty objects by
the positive indexed designated empties. The other clauses are unchanged.
The new module InternalTCObstruction defines the literal first-order
sentence and evaluates it against its semantic Core. It proves
unsatisfiability, not relative consistency. The original positive endpoint
is not altered.

Lean 4.24.0 / mathlib v4.24.0:
- lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity/InternalTCObstruction.olean StrictHomogeneity/InternalTCObstruction.lean
- lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity.olean StrictHomogeneity.lean
- lake env lean --trust=0 FinalAudit.lean
- python3 scripts/audit.py

All exited successfully. FinalAudit.log and audit-summary.txt report
148 audited declarations, seven new. No custom axioms or sorryAx.
The original 86 modules were not freshly rebuilt; their preceding
verification evidence is retained. The workflow now includes 87 modules.

The proof uses pure-language Separation, Foundation, Pairing, the least
inductive index set, graph evaluation, the successor power law, and
surjectivity to obtain a nonempty base tier. The predicate of strict
descendancy is universal over transitive supersets of the extension.
A transitive bounding set is obtained directly from self-exclusion.
The induction predicate does not mention external F. Neither the
injectivity nor coherence of F is needed for the obstruction.
