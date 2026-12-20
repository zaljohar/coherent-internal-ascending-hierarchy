# Reduced language verification — 2026-12-20

The prior 83 independently kernel-checked modules are unchanged. The
new InternalReducedFO module was compiled with lean --trust=0, the
aggregate import and FinalAudit were recompiled at trust=0, and the
repository-wide source and recorded-axiom/log audit passed with 113
declarations. Only the standard Lean axioms propext, Classical.choice
and Quot.sound (or subsets thereof) occur in the endpoints.

The checked endpoints include both directions of satisfiability
equivalence and a direct interpretation of NF from every reduced model.
The language uses ExactFO.lang Empty, so it has no constant symbols;
only_unary_function excludes other arities.

The unchanged prior baseline full-verify.log is not a fresh run of all
83 previous modules. scripts/verify.sh now lists the new module as well,
so a full rerun will check all 84 modules and the updated FinalAudit.
