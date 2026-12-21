# Rank comparison semantic verification — 2026-12-21

New module: StrictHomogeneity/RankSemantics.lean. The original
MarkedRank.rankCmp, source theory, hierarchy theory, and NF endpoint
are unchanged.

The new development interprets every syntactic clause of the existing
rank comparator. Using exact pure ZF Separation, local Replacement,
Foundation, Extensionality, Pairing, Union, Power Set and Infinity it
proves:

- rankCmp_eval: exact meaning of the existing pure syntax.
- histories_agree / level_unique: internal ordinal histories agree on
  their overlap, without external well-foundedness.
- level_exists_unique_of_ZF: every internal ordinal has a unique level.
- transitive_container: every object has a transitive container, via
  internally finite union recursion and Replacement.
- rank_exists_unique_of_ZF: every object has a unique rank, defined as
  the least ordinal whose level contains every member of the object.
- mem_level_iff: membership in a level iff the object's rank belongs
  to its index ordinal.
- rankCmp_ordinary_of_ZF: for every model of the exact pure ZF
  axioms and all objects x,y, rankCmp evaluates to true iff their
  ordinary ranks r,s satisfy r ∈ s. Neither rank witnesses nor a
  rank-existence axiom are additional hypotheses.

Fresh successful commands (Lean 4.24.0, mathlib v4.24.0):
  lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity/RankSemantics.olean StrictHomogeneity/RankSemantics.lean
  lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity.olean StrictHomogeneity.lean
  lake env lean --trust=0 FinalAudit.lean
  python3 scripts/audit.py

FinalAudit.log and audit-summary.txt record 124 passing endpoint axiom
checks, including the 11 new rank declarations. No custom axioms,
sorryAx or admissions are used. Older 84 module checks are retained,
not represented as a fresh clean full rebuild. scripts/modules.txt
now contains 85 modules, and scripts/verify.sh checks the full sequence.
