# All-internal-index global shift — completed

**Reduced-language update.** The current target is FO(∈,=,F), with no constants or extra primitive functions. InternalReducedFO.lean kernel-checks the existential hierarchy sentence, model expansion and reduction in both directions, and the NF interpretation in every reduced model. The following exposition uses the auxiliary evaluations solely to describe the construction. See [README.md](README.md) for the exact reduced axioms.

The covering, transport and global-shift obligations of the two previous
checkpoints are discharged. The endpoints now include:

* `StrictHomogeneity.RealEmpty.boffa_to_internal_hierarchy`: a model of the
  internally indexed hierarchy with actual internal omega, the two graph sets,
  nonempty extensionality, the pure-membership ambient ZF schemata, the global
  external function, and the NF interpretation.
* `StrictHomogeneity.RealEmpty.InternalExact.boffa_to_internal_exact`: literal
  finitary first-order relative satisfiability in the auxiliary evaluation
  language.
* `StrictHomogeneity.RealEmpty.InternalExact.exact_interprets_NF`: direct
  interpretation in every model of that first-order theory, not only in the
  constructed model.
* `StrictHomogeneity.RealEmpty.InternalExact.internal_exact_to_NF`: passage
  from the first-order hierarchy's satisfiability to full NF satisfiability.
* `StrictHomogeneity.RealEmpty.InternalExact.end_to_end`: both satisfiability
  conclusions from the exact Boffa-ZF theory.

The source premise is satisfiability of the first-order Boffa-ZF theory,
defined using Scott cardinals with ordinary rank comparison. In ordinary
first-order metatheory, completeness identifies satisfiability with syntactic
consistency. No claim is made that Boffa-ZF itself has been proved consistent,
or that the relative consistency implication has been arithmetized inside a
particular weak metatheory. No assumption of standard internal naturals,
saturation of the input model, or eventual coverage is required. Saturation
is constructed using a nonprincipal ultrapower, and coverage is constructed
using the diagonal scheduler.

The first-order target uses auxiliary successor, tier and empty evaluation,
and unordered-pair operations; the actual graph objects are sets. The empty
evaluation at n denotes e_(n+1), and the graph eGraph has domain the nonzero
naturals. The auxiliary functions are constrained only where needed; they
are fixed to identity off the natural numbers in the constructed model.
Pure separation and replacement do not use ANY of these functions, including
F. No global direct-image condition outside successor tiers is imposed.

See INTERNAL-INDEX-PROOF.md for the construction and the module graph.
