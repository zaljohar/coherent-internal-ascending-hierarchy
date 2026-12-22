# Verification of global injectivity and tierwise surjectivity

2026-12-22. Lean 4.24.0, mathlib v4.24.0.

The new source is StrictHomogeneity/InternalSetGlobal.lean.
globalInjectFO is an unguarded universal injectivity condition. globalFO
uses the original power clause, tierwise surjectivity clause, and coherence
clause, with no forward-range or tierwise injectivity conjunct. These are
bound in globalAx together with the unchanged hierarchy definitions and
other clauses. eval_global_hierarchy proves the exact satisfaction theorem.

The shift-free fragment PowerCore contains only zero, internal omega and
leastness, graph totality, marker properties, transitive exclusion and
the power law. It contains no F. The internal disjointness proof constructs
the induction subsets using pure membership Separation: first propagating
base members via singletons to disprove overlap with a positive tier,
then inducting on the first index while universally quantifying the
second. Nonempty overlap in positive tiers reduces to predecessor
overlap; memberless overlap forces equality of markers' indices.
This proves disjointness for arbitrary internal, potentially nonstandard,
indices. Neither F-containing induction nor pairwise disjointness is assumed.

global_forward uses global injectivity, outside identity, a singleton,
coherence, restricted surjectivity and the derived disjointness.
direct_global_injective uses previous tierwise bijectivity, derived
disjointness, successor injectivity (from Foundation and Pairing),
and outside identity.

The new module was compiled with:

    lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity/InternalSetGlobal.olean StrictHomogeneity/InternalSetGlobal.lean

Exit status 0. The module, expanded root aggregate and FinalAudit were
checked with --trust=0 against cached checked dependencies. The repository
audit script passed its endpoint axiom allowlist and source/log checks.
All thirteen new endpoint reports list only propext, Classical.choice
and Quot.sound. See InternalSetGlobal.log and audit-summary.txt.
The actual model equivalence includes both earlier Set theories and yields
the relative satisfiability implication from Boffa-ZF.

The preceding repository and verification history are retained. A fresh
rebuild of all dependencies and a remote GitHub Actions run were not
performed on this turn. The module list and FinalAudit extend the existing
workflow to include the new source and endpoints.
