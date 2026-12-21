# Internally Indexed Coherent Ascending Power Hierarchy

**Version 2 — transitive membership exclusion and exactly one memberless object outside the hierarchy.**

The current theory is the literal first-order theory
[`InternalTCConsistency.Theory`](StrictHomogeneity/InternalTCConsistency.lean).
It is relatively consistent with Boffa–ZF, and the constructed model admits an interpretation of full New Foundations (NF).

## 1. Language

The language is finitary first-order logic $\mathsf{FoL}(\in,=,F)$.

- $\in$ is the binary membership relation of the ambient universe.
- $=$ is logical equality.
- $F$ is a total unary function symbol, representing the external coherent shift.

There are **no other primitive symbols**. In particular, the tier assignment and the designated memberless-object assignment are internal set-coded graphs, not primitive function symbols. The shift $F$ is a function of the ambient first-order structure; its graph is not required to be an internal set.

## 2. Definitions and notational conventions

All the following expressions abbreviate first-order formulas; they are not new primitives.

| Abbreviation | Definition |
| --- | --- |
| Nonemptiness: $\operatorname{NE}(x)$ | $\exists t\,(t\in x)$ |
| Subset: $\operatorname{Sub}(x,y)$, also $x\subseteq y$ | $\forall t\,(t\in x\to t\in y)$ |
| Successor: $\operatorname{Succ}(x,y)$ | $\forall t\,(t\in y\leftrightarrow(t\in x\lor t=x))$ |
| Inductivity: $\operatorname{Ind}_z(a)$ | $z\in a\land\forall x(x\in a\to\exists y(y\in a\land\operatorname{Succ}(x,y)))$ |
| Pair: $\operatorname{Pair}(t,x,y)$ | $\forall u\,(u\in t\leftrightarrow(u=x\lor u=y))$ |
| Ordered pair: $\operatorname{Ord}(t,x,y)$ | $\exists a\exists b\,(\operatorname{Pair}(a,x,x)\land\operatorname{Pair}(b,x,y)\land\operatorname{Pair}(t,a,b))$ |
| Graph evaluation: $\operatorname{Edge}(k,x,y)$ | $\exists t\,(\operatorname{Ord}(t,x,y)\land t\in k)$ |
| Transitivity: $\operatorname{Trans}(t)$ | $\forall a\forall b\,((a\in t\land b\in a)\to b\in t)$ |
| Strict descent: $\operatorname{Desc}(y,x)$ | $\forall t\,((\operatorname{Trans}(t)\land\operatorname{Sub}(x,t))\to y\in t)$ |

The predicate `Desc` expresses membership in every transitive set containing all members of $x$. Where the transitive closure $\operatorname{TC}(x)$ exists, it is precisely the predicate $y\in\operatorname{TC}(x)$. This definition does not add a primitive transitive-closure operation or a separate transitive-closure existence axiom.

For four variables $z,w,g,h$, define:

$$
\begin{aligned}
I(n)&\;\equiv\; n\in w,\\
J(n)&\;\equiv\; I(n)\land n\ne z,\\
P_g(n,p)&\;\equiv\;\operatorname{Edge}(g,n,p),\\
E_h(n,e)&\;\equiv\;\operatorname{Edge}(h,n,e).
\end{aligned}
$$

Unique existence $\exists!y\,\phi(y)$ abbreviates
$\exists y\,(\phi(y)\land\forall v(\phi(v)\to v=y))$, with $v$ fresh.
Multiple quantified variables denote nested quantifiers. Bounded quantifiers are abbreviations for ordinary first-order quantifiers.

## 3. Ambient axioms

**Axiom 1 — Nonempty Extensionality.** Nonempty sets with the same elements are equal.

$$
\forall x\forall y\left[
(\operatorname{NE}(x)\land\forall t(t\in x\leftrightarrow t\in y))
\to x=y\right].
$$

**Axiom 2 — Empty Object.** There exists a memberless object.

$$
\exists x\,\neg\operatorname{NE}(x).
$$

**Axiom 3 — Pairing.** For any two objects there is a set containing exactly those objects.

$$
\forall x\forall y\exists a\forall t\,
(t\in a\leftrightarrow(t=x\lor t=y)).
$$

**Axiom 4 — Union.** Every set has a union.

$$
\forall a\exists b\forall t\,
(t\in b\leftrightarrow\exists x(x\in a\land t\in x)).
$$

**Axiom 5 — Power Set.** For every object there exists a set containing exactly its subsets. This includes all memberless objects.

$$
\forall a\exists b\forall x\,
(x\in b\leftrightarrow\operatorname{Sub}(x,a)).
$$

**Axiom 6 — Infinity.** There exists a set containing a memberless object and closed under successor.

$$
\exists a\left[
\exists e(\neg\operatorname{NE}(e)\land e\in a)
\land\forall x(x\in a\to\exists y(y\in a\land\operatorname{Succ}(x,y)))
\right].
$$

**Axiom 7 — Foundation.** Every nonempty set has a membership-minimal element.

$$
\forall a\left[\operatorname{NE}(a)\to
\exists y(y\in a\land\forall t(t\in y\to t\notin a))\right].
$$

**Axiom 8 — Separation Schema.** Every pure-membership formula defines a subset of any given set. For each formula $\varphi(x,\bar p)$ of $\mathsf{FoL}(\in,=)$, with a finite tuple of parameters $\bar p$:

$$
\forall\bar p\;\forall a\exists b\forall x\,
(x\in b\leftrightarrow(x\in a\land\varphi(x,\bar p))).
$$

**Axiom 9 — Replacement Schema.** The image of a set under a uniquely valued pure-membership formula is a set. For each formula $\psi(x,y,\bar p)$ of $\mathsf{FoL}(\in,=)$:

$$
\begin{aligned}
\forall\bar p\;\forall a\bigl[&
(\forall x(x\in a\to\exists!y\,\psi(x,y,\bar p)))\\
&\to\exists b\forall y(y\in b\leftrightarrow
\exists x(x\in a\land\psi(x,y,\bar p)))\bigr].
\end{aligned}
$$

The set variable $b$ is fresh in each schema. Neither schema permits $F$. The Axiom of Choice is not assumed. Extensionality is restricted to nonempty objects.

## 4. Axiom 10 — Internally Indexed Coherent Hierarchy

There exist four shared witnesses $z,w,g,h$ satisfying the fourteen clauses below simultaneously. Formally this is **one finite first-order sentence**:

$$
\exists z\exists w\exists g\exists h\;
\bigwedge_{i=1}^{14} C_i(z,w,g,h).
$$

Here $z$ is the distinguished genuine empty set, $w$ is its least inductive set, $g$ is the internal tier graph, and $h$ is the internal designated-empty graph. The following clauses are in the order of the literal Lean definition `InternalTCConsistency.body`.

### 10.1 (C1) — Genuine Empty Object

The chosen zero is memberless.

$$
\neg\operatorname{NE}(z).
$$

### 10.2 (C2) — Inductivity

The chosen index set is inductive.

$$
\operatorname{Ind}_z(w).
$$

### 10.3 (C3) — Least Inductive Set

The index set is contained in every inductive set based on the chosen zero.

$$
\forall a(\operatorname{Ind}_z(a)\to\operatorname{Sub}(w,a)).
$$

### 10.4 (C4) — Tier Graph Domain

Every entry of the tier graph is an ordered pair whose first coordinate is an internal natural number.

$$
\forall t(t\in g\to\exists n\exists p(I(n)\land\operatorname{Ord}(t,n,p))).
$$

### 10.5 (C5) — Empty-Object Graph Domain

Every entry of the empty-object graph is an ordered pair whose first coordinate is a positive internal natural number.

$$
\forall t(t\in h\to\exists n\exists e(J(n)\land\operatorname{Ord}(t,n,e))).
$$

### 10.6 (C6) — Tier Existence and Uniqueness

There is exactly one tier at every internal natural-number index.

$$
\forall n(I(n)\to\exists!p\,P_g(n,p)).
$$

### 10.7 (C7) — Empty-Object Existence and Uniqueness

There is exactly one designated empty object at every positive internal index.

$$
\forall n(J(n)\to\exists!e\,E_h(n,e)).
$$

### 10.8 (C8) — Emptiness of Designated Objects

Each designated empty object is memberless.

$$
\forall n\forall e((J(n)\land E_h(n,e))\to\neg\operatorname{NE}(e)).
$$

### 10.9 (C9) — Distinct Empty Objects

Different positive indices have different designated empty objects.

$$
\forall n\forall m\forall e\,
((J(n)\land J(m)\land E_h(n,e)\land E_h(m,e))\to n=m).
$$

### 10.10 (C10) — Transitive Membership Exclusion

No strict descendant of an element of a tier is an element of that same tier.

$$
\boxed{\forall n\forall p\forall x\forall y\,
((I(n)\land P_g(n,p)\land x\in p\land\operatorname{Desc}(y,x))
\to y\notin p).}
$$

In functional notation, this says that if $x\in P(n)$ and $y\in\operatorname{TC}(x)$, then $y\notin P(n)$, wherever the transitive closure exists. The actual axiom uses the formula $\operatorname{Desc}$ defined in Section 2.

### 10.11 (C11) — Exhaustion of Memberless Objects

Every memberless object is either the genuine empty set or one of the designated positive-tier urelements.

$$
\forall x\bigl(\neg\operatorname{NE}(x)\to
(x=z\lor\exists n(J(n)\land E_h(n,x)))\bigr).
$$

### 10.12 (C12) — Genuine Empty Set Outside the Hierarchy

The chosen zero is not a member of any tier.

$$
\forall n\forall p((I(n)\land P_g(n,p))\to z\notin p).
$$

Together with the successor-power law, C8–C9 and C11–C12 ensure that the designated memberless objects occur in their respective positive tiers and that exactly one memberless object, $z$, lies outside all tiers.

### 10.13 (C13) — Outside Identity

The coherent shift fixes every object that belongs to no tier.

$$
\forall x\left[
\neg\exists n\exists p(I(n)\land P_g(n,p)\land x\in p)
\to F(x)=x\right].
$$

### 10.14 (C14) — Successor Powers and Coherent Shift

For successive internal indices and their evaluated tiers, the successor is the full nonempty power of the preceding tier, with its own designated memberless object. The shift maps onto the successor tier and preserves adjacent membership.

Define the common guard:

$$
\begin{aligned}
T(n,m,p,q,e)\;\equiv\;&I(n)\land I(m)\land\operatorname{Succ}(n,m)\\
&\land P_g(n,p)\land P_g(m,q)\land E_h(m,e).
\end{aligned}
$$

The exact clause is

$$
\forall n\forall m\forall p\forall q\forall e
\left(T(n,m,p,q,e)\to(B_1\land B_2\land B_3\land B_4)\right),
$$

where the four guarded consequents are:

**B1 — Exact successor power.** The next tier consists of all nonempty subsets of the preceding tier and its designated empty object.

$$
\forall y\,(y\in q\leftrightarrow
((\operatorname{NE}(y)\land\operatorname{Sub}(y,p))\lor y=e)).
$$

**B2 — Forward shift.** Every element of the preceding tier is sent into the next tier.

$$
\forall x(x\in p\to F(x)\in q).
$$

**B3 — Surjectivity.** Every element of the next tier is the image of an element of the preceding tier.

$$
\forall y(y\in q\to\exists x(x\in p\land F(x)=y)).
$$

**B4 — Adjacent membership preservation.** The shift preserves and reflects membership between adjacent tiers.

$$
\forall x\forall y\,
((x\in p\land y\in q)\to(x\in y\leftrightarrow F(x)\in F(y))).
$$

With the witnesses fixed, the unique tier and designated-empty graph values may be written as $P(n)$ and $e(n)$, respectively; $w$ may be written $\omega$, and $z$ may be written $0$. The successor notation $n+1$ denotes the unique successor. None of these notations changes the signature.

## 5. Scope of the theory and verified results

Pairwise tier disjointness is **not an independent axiom** of this revision. The constructed model retains it. Tierwise injectivity and direct-image coherence on positive tiers follow from the transition conditions and nonempty extensionality. No global membership automorphism is asserted.

The source theory Boffa–ZF is pure-language ZF with a total bijective membership automorphism $j$ and the Scott-cardinal power shift: some Scott cardinal $\kappa$ has a representative $a\in\kappa$ for which $j(\kappa)$ is the Scott cardinal of the power set of $a$. A Scott cardinal is the set of equinumerous sets of least rank, using an internally represented bijection for equinumerosity. The ZF separation and replacement schemas do not include $j$.

The current Lean endpoints are in the namespace `StrictHomogeneity.RealEmpty.InternalTCConsistency`:

| Declaration | Meaning |
| --- | --- |
| `hierarchyAx` | The literal finite hierarchy sentence comprising C1–C14 |
| `Theory` | The exact revised first-order theory |
| `final_realize` | The constructed hull satisfies every axiom of the revised theory |
| `boffa_to_revised` | Boffa–ZF satisfiability implies revised-theory satisfiability |
| `boffa_to_revised_hierarchy` | The same model satisfies the revised theory and carries a verified full NF interpretation |

Thus ordinary first-order completeness gives the relative consistency implication

$$
\operatorname{Con}(\mathsf{Boffa\text{-}ZF})
\Longrightarrow \operatorname{Con}(\mathsf{H_{TC}}).
$$

The same construction gives an NF model on the members of the initial tier, with interpreted membership

$$
x\in_{\mathrm{NF}} y\quad\Longleftrightarrow\quad x\in F(y).
$$

This is a verified construction of a model of the revised theory with an NF interpretation, **not** a claim that every arbitrary model of the revised axioms has already been proved to interpret NF. The Lean endpoints concern first-order satisfiability; no separate arithmetic formalization of consistency is claimed.

## 6. Reproducibility

Lean 4.24.0, mathlib v4.24.0. Run the existing verification script from the repository root:

```sh
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.DirectLimit Mathlib.Tactic
bash scripts/verify.sh
```

The archive retains the prior verification receipts; the affected dependency chain, revised theory module, aggregate import and final axiom audit were checked at trust level zero. The reported revised endpoints use no custom axioms or admitted proofs. See the [verification record](verification/TC-CONSISTENCY-VERIFICATION.md) and [final axiom audit](verification/FinalAudit.log).

The mathematical construction is described in [TC-CONSISTENCY.md](TC-CONSISTENCY.md). Earlier presentations and the files under [paper/](paper/) are historical; they do not present the current positive consistency proof. The authoritative current axioms are the ones displayed above and in [InternalTCConsistency.lean](StrictHomogeneity/InternalTCConsistency.lean).

