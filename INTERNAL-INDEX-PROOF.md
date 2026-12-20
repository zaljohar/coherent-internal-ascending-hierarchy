# Internally indexed coherent ascending powers: completed construction

**Reduced-language update.** The current target is FO(∈,=,F), with no constants or extra primitive functions. InternalReducedFO.lean kernel-checks the existential hierarchy sentence, model expansion and reduction in both directions, and the NF interpretation in every reduced model. The following exposition uses the auxiliary evaluations solely to describe the construction. See [README.md](README.md) for the exact reduced axioms.

## The target
The pure membership/equality ambient theory has nonempty extensionality,
empty-object existence, Pairing, Union, Power Set, Infinity, Foundation,
and unrestricted Separation and Replacement in the pure membership/equality
language only. In particular the pure power set contains all empty objects.

Choose a zero object and its least inductive set omega. The tier evaluations
P(n) are indexed by ALL members of omega. There are actual sets coding the
Kuratowski-pair graphs of P on omega and of e on the nonzero naturals.
For each n in omega let d(n) denote e(n+1). Then d(n) is empty, the d(n)
are pairwise distinct, and

    y ∈ P(n+1) iff ((∃x x∈y) and ∀x(x∈y → x∈P(n))) or y=d(n).

All tiers P(n) are pairwise disjoint. A single total external unary function
F maps P(n) bijectively onto P(n+1), fixes objects outside the tier union,
and satisfies direct-image coherence on every successor tier:

    u ∈ F(y) iff ∃x(x∈y and F(x)=u), for y∈P(n+1).

Consequently F(P(n))=P(n+1) and F(d(n))=d(n+1).
The exact first-order theory in InternalExactFO.lean uses auxiliary total
successor, P and d evaluation functions, a pair operation and constants for
zero, omega and the two graph sets. All sentences have finitely many
quantifiers; ambient Separation and Replacement are schemata only for
pure membership/equality formulas. The evaluation operations specify the
graph-set interpretation, not new external coherence functions.

## 1. Uniform ambiguity in the source

From a model of Boffa-ZF extract an internal seed a and an internal
bijection j(a) ≃ Pow(a). Let B(n) be the internally recursive nth
iterated powerset of a, for every n in omega. Its graph is set-coded.
Power-lifting the seed bijection using internal induction gives the
corresponding bijections at all internal n.

For a fixed finite closed typed formula phi, let p(n) be its truth
in the powerset window starting at B(n). This is a pure definable
predicate. Automorphism invariance and the power-lifted bijections give
p(n) iff p(j(n)+1). If p differs from p(0), there is a least internal
disagreement k. The increasing map n↦j(n)+1 maps omega onto the
nonzero naturals and preserves disagreement, so k=j(k)+1. This is
impossible since the automorphism preserves the pure definable parity
predicate. Thus all internal windows, including those beginning at
nonstandard n, have the same finite typed theory.

## 2. Genuine empty objects

In the source let w be its omega, 0 its empty set and L=Pow(Pow(w)).
Let c(n,m)={L,⟨n,m⟩}, for n,m in w. The code map is injective and its
range lies outside the low-rank region containing all naturals.
Define the injective pure-definable g to shift c(n,m) to c(n,m+1)
and fix other objects. Let h be its inverse on its range and 0 on
its complement. Define R(x,y) iff x∈h(y) in the source membership.
Then h(g(x))=x; nonempty extensions have unique representatives;
every c(n,0) is genuinely R-empty and these objects are all distinct.
Pairing, Union, Power Set, Infinity, Foundation, pure Separation and
pure Replacement are verified for R by the recoding modules.

Using pure internal recursion let T(0) be the tagged image of a,
and T(n+1) be the image of Pow(T(n)) under the map sending 0 to c(n,0)
and other payloads to their g-representative. Set P(n)=g(T(n)).
The zero marker, nonempty-power law, tier disjointness, and the two
internal graph objects are verified in InternalEmptyTiers.lean.
Finite coherent recodings of powerset windows give all-internal-window
ambiguity for these actual R tiers (InternalRecodedWindows.lean).
There is no need to assume a single coherent all-index recoding family.

## 3. Build one saturated source and a covering chain inside it

Take a nonprincipal natural-index ultrapower of the original Boffa-ZF
model. The diagonal map is elementary, so the ultrapower is again a
model of exactly the source theory. It is countably saturated for
one-variable types with parameters: for each coordinate k choose a
witness of the largest realizable initial segment of the type of length
at most k. Finite satisfiability and Los's theorem make every fixed
finite fragment realizable on an ultrafilter-large set, so these
coordinate witnesses realize the entire type in the ultrapower.
The proof is in InternalSaturation.lean; no saturation is postulated
in the endpoint.

Recoding now takes place in this single fixed monster source. Partition
all its internal indices into external successor components: n,m are
equivalent when connected by finitely many standard successor or
predecessor steps. Each component is externally countable; its genuine
finite typed formulas are countable and every formula lies in a finite
standard window. The unshifted and shifted component structures are
elementarily equivalent by Section 2. The coherent recoded membership
is pure definable in the source. A typed formula with tier parameters
translates to a pure source formula, so countable saturation applies to
its complete type. In particular both forward and backward extensions
of a finite complete elementary tuple are realized in the fixed monster.

For the covering chain take an auxiliary countable language interpreting
the recoded membership, naming zero, omega, P-graph and e-graph, and
including their evaluation, successor and pair operations. The external
F is NOT in this hull language. Each state consists of a countable
elementary substructure (hull) of this expanded structure and a complete
finite partial elementary tuple on each successor component, with its
recorded values in the hull. Initially all tuples are empty, valid by
component ambiguity. A request is an index in the hull, an element of
one of the two corresponding tiers in the hull, and a direction. Its
matching value is found by the saturated one-point extension lemma.
Append it to the relevant component tuple and enlarge the hull to a
countable elementary hull containing the old one and the new values.
All recorded matches are retained.

Enumerate all requests from each state using its countability. At step
n process the request numbered (Nat.unpair n).2 from the earlier
stage (Nat.unpair n).1. This stage is at most n. The diagonal scheduler
is constructed recursively, and every request at every stage is
fulfilled at a later stage. The union of the hulls is elementary by
the Tarski-Vaught test. Its graph is the union of all partial graphs.
Atomic elementarity makes this union functional, injective, typed,
and adjacency-preserving. Every index and every tier member of the
union occurs at some finite stage, hence every forward AND backward
requirement for every internal index is covered.

This avoids transport of finite maps across changing ambient carriers.
Instead, the recoded hierarchy and all its graph parameters are
transported by elementary restriction to a hull in the same monster.
Elementary restriction preserves all pure sentences; the successor,
tier and pair operations preserve the hull. Elementarity recovers both
coordinates of any coded ordered pair in the hull and also the unique
predecessor of a successor in the hull. Thus the actual graph sets
restrict to exactly the intended functions, with no stray entries.
The least inductive omega, the exact nonempty-power law (including the
reverse implication), the pairwise disjoint tiers, and every genuinely
empty marker are retained in the final model.

## 4. Glue and interpret NF

At every index in the final internal omega, coverage gives a bijection
between the final tier and its successor; adjacency coherence follows
from the union graph. Pairwise disjointness makes their union a single
total function F when extended by the identity outside all tiers.
Every element of a successor-tier object belongs to the preceding tier;
the coherent bijections then yield exactly the direct-image equivalence.
Nonempty extensionality yields F(P(n))=P(n+1); emptiness and the unique
marker in the next tier yield F(d(n))=d(n+1).

Use the standard finite iterates of the internal successor just for the
interpretation of NF. On P(0) define x ∈_NF y iff x R F(y).
For a stratified formula lift every variable to its finite stratification
type by the appropriate finite iteration of F. Coherence identifies the
truth values with their typed translations. Pure Separation and the
full successor-tier law realize the desired extension, replacing an
empty extension by that tier's designated genuine empty representative.
Pull it back to P(0). Nonempty extensionality and uniqueness of the
designated empty at P(1) give extensionality in the interpreted NF.
The inverse image of d(0) is the NF empty set. This argument is
formalized not only for the constructed model but for any model of
the literal first-order target (InternalInterpretation.lean).

## 5. Verified declarations

* InternalCoveringChain: actual diagonal schedule, chain_covers.
* InternalRecodedTransport: pure and typed recoded elementarity.
* InternalRecodedMove, InternalIndexTransport: recoded one-point
  extension in an elementary extension, and total definable graphs.
* InternalSaturation, InternalFormulaCountable, InternalSaturatedMove:
  actual saturated ultrapower, countability, saturated one-point moves.
* InternalComponentTuples, InternalMonsterChain, InternalMonsterCoverage,
  InternalMonsterLimit: complete finite component tuples, elementary
  hull extension, forward/backward requests, elementary union and actual
  coverage.
* InternalBoffaMonster, InternalHierarchyHull, InternalGlobalConstruction:
  saturated Boffa source, auxiliary elementary hull, actual global
  covered graph and bijections.
* InternalGlobalFunction, InternalFinalIndex: direct-image F, internal
  omega, graph sets and all evaluations in the final hull.
* InternalFinalEndpoint: boffa_to_internal_hierarchy.
* InternalExactFO: boffa_to_internal_exact and end_to_end.
* InternalInterpretation: exact_interprets_NF and internal_exact_to_NF.

The endpoints use first-order satisfiability as the formal metatheoretic
notion. Ordinary completeness gives the relative consistency statement.
No claim of an arithmetized proof in a specified weak metatheory is made.
