import StrictHomogeneity.InternalSetSimplified

namespace StrictHomogeneity.RealEmpty.InternalSetCompact
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (A Edge edge)
open CoherentTagged (Successor)
open InternalTCObstruction (Desc)
open InternalSetSimplified
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {M : Type}
variable {R : M → M → Prop} {F : M → M} {S : M → Prop} {z w gp ge : M}

/-- Exactly the proposed single, doubly guarded unique-existence formula. -/
def CompactBijection (R : M → M → Prop) (F : M → M) (p q : M) : Prop :=
  ∀ x y, R x p → R y q →
    (∃! X, R X q ∧ F x = X) ∧ (∃! Y, R Y p ∧ F Y = y)

def CompactTransition (R : M → M → Prop) (F : M → M) (w gp ge : M) : Prop :=
  ∀ n m p q e, R n w ∧ R m w ∧ Successor R n m ∧ Edge R gp n p ∧ Edge R gp m q ∧ Edge R ge m e →
    (∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e) ∧
    CompactBijection R F p q ∧
    (∀ y, R y q → ∀ u, R u (F y) ↔ ∃ x, R x y ∧ F x = u)

structure CompactCore (R : M → M → Prop) (F : M → M) (S : M → Prop) (z w gp ge : M) : Prop where
  zero : ¬ ∃ v, R v z
  zeroSet : S z
  omega : R z w ∧ ∀ i, R i w → ∃ j, R j w ∧ Successor R i j
  least : ∀ a, (R z a ∧ ∀ i, R i a → ∃ j, R j a ∧ Successor R i j) → InternalReduced.Sub R w a
  pDomain : ∀ t, R t gp → ∃ n p, R n w ∧ InternalReduced.Ord R t n p
  eDomain : ∀ t, R t ge → ∃ n e, (R n w ∧ n ≠ z) ∧ InternalReduced.Ord R t n e
  pTotal : ∀ n, R n w → ∃ p, Edge R gp n p ∧ ∀ u, Edge R gp n u → u = p
  eTotal : ∀ n, R n w ∧ n ≠ z → ∃ e, Edge R ge n e ∧ ∀ u, Edge R ge n u → u = e
  empty : ∀ n e, (R n w ∧ n ≠ z) ∧ Edge R ge n e → ¬ ∃ v, R v e
  distinct : ∀ n m e, (R n w ∧ n ≠ z) ∧ ((R m w ∧ m ≠ z) ∧ (Edge R ge n e ∧ Edge R ge m e)) → n = m
  exclusion : ∀ n p x y, R n w ∧ (Edge R gp n p ∧ (R x p ∧ Desc R y x)) → ¬ R y p
  exhaust : ∀ x, ¬ S x → ∃ n, (R n w ∧ n ≠ z) ∧ Edge R ge n x
  outside : ∀ x, (¬ ∃ n p, R n w ∧ Edge R gp n p ∧ R x p) → F x = x
  transition : CompactTransition R F w gp ge

/-- Locally the two descriptions agree provided both tiers are inhabited. -/
theorem compact_bijection_iff {p q : M} (hp : ∃ x, R x p) (hq : ∃ y, R y q) :
    CompactBijection R F p q ↔
      (∀ x, R x p → R (F x) q) ∧
      (∀ x y, R x p → R y p → F x = F y → x = y) ∧
      (∀ y, R y q → ∃ x, R x p ∧ F x = y) := by
  constructor
  · intro h
    obtain ⟨x₀,hx₀⟩ := hp
    obtain ⟨y₀,hy₀⟩ := hq
    have hr : ∀ x, R x p → R (F x) q := by
      intro x hx
      obtain ⟨X,⟨hX,heq⟩,_⟩ := (h x y₀ hx hy₀).1
      simpa [heq] using hX
    refine ⟨hr,?_,?_⟩
    · intro x y hx hy heq
      obtain ⟨Y,_,hun⟩ := (h x (F x) hx (hr x hx)).2
      exact (hun x ⟨hx,rfl⟩).trans (hun y ⟨hy,heq.symm⟩).symm
    · intro y hy
      obtain ⟨Y,hY,_⟩ := (h x₀ y hx₀ hy).2
      exact ⟨Y,hY⟩
  · rintro ⟨hr,hi,hs⟩ x y hx hy
    obtain ⟨Y,hY,heq⟩ := hs y hy
    exact ⟨⟨F x,⟨hr x hx,rfl⟩,fun X hX => hX.2.symm⟩,
      ⟨Y,⟨hY,heq⟩,fun t ht => hi t Y ht.1 hY (ht.2.trans heq.symm)⟩⟩

/-- Without assuming any tier inhabitation, the compact axiom forces every
tier to be inhabited. If one were empty, its successor would be the singleton
marker; the next tier would contain a marker and a distinct singleton. The
compact axiom at that next step gives preimages of both in the singleton tier,
a contradiction. This is an internal-index argument and uses no induction
in the language with F. -/
theorem compact_tier_nonempty (C : CompactCore R F S z w gp ge) (hpairs : HasPairs R)
    {n p : M} (hn : R n w) (hp : Edge R gp n p) : ∃ x, R x p := by
  classical
  by_contra hne
  obtain ⟨m,hm,hsm⟩ := C.omega.2 n hn
  have hmz : m ≠ z := fun h => C.zero ⟨n,h ▸ (hsm n).2 (Or.inr rfl)⟩
  obtain ⟨q,hq,_⟩ := C.pTotal m hm
  obtain ⟨e,he,_⟩ := C.eTotal m ⟨hm,hmz⟩
  have pow := (C.transition n m p q e ⟨hn,hm,hsm,hp,hq,he⟩).1
  have heq : R e q := (pow e).2 (Or.inr rfl)
  have hsingle : ∀ x, R x q → x = e := by
    intro x hx
    rcases (pow x).1 hx with ⟨⟨v,hv⟩,hsub⟩|h
    · exact False.elim (hne ⟨v,hsub v hv⟩)
    · exact h
  obtain ⟨k,hk,hsk⟩ := C.omega.2 m hm
  have hkz : k ≠ z := fun h => C.zero ⟨m,h ▸ (hsk m).2 (Or.inr rfl)⟩
  obtain ⟨r,hr,_⟩ := C.pTotal k hk
  obtain ⟨d,hd,_⟩ := C.eTotal k ⟨hk,hkz⟩
  obtain ⟨pow',bij',_⟩ := C.transition m k q r d ⟨hm,hk,hsk,hq,hr,hd⟩
  have hdr : R d r := (pow' d).2 (Or.inr rfl)
  let a := sing hpairs e
  have hea : R e a := (sing_mem hpairs e e).2 rfl
  have har : R a r := (pow' a).2 (Or.inl ⟨⟨e,hea⟩,
    fun v hv => (sing_mem hpairs e v).1 hv ▸ heq⟩)
  obtain ⟨u,⟨hu,hfu⟩,_⟩ := (bij' e d heq hdr).2
  obtain ⟨v,⟨hv,hfv⟩,_⟩ := (bij' e a heq har).2
  have hue := hsingle u hu
  have hve := hsingle v hv
  have hda : d = a := hfu.symm.trans ((congrArg F (hue.trans hve.symm)).trans hfv)
  exact C.empty k d ⟨⟨hk,hkz⟩,hd⟩ ⟨e,hda.symm ▸ hea⟩

theorem compact_to_direct (C : CompactCore R F S z w gp ge) (hpairs : HasPairs R) :
    NewCore R F S z w gp ge := by
  refine ⟨C.zero,C.zeroSet,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.exclusion,C.exhaust,C.outside,?_⟩
  intro n m p q e H
  obtain ⟨pow,bij,coh⟩ := C.transition n m p q e H
  have hp := compact_tier_nonempty C hpairs H.1 H.2.2.2.1
  have hq : ∃ y, R y q := ⟨e,(pow e).2 (Or.inr rfl)⟩
  obtain ⟨range,inj,surj⟩ := (compact_bijection_iff hp hq).1 bij
  exact ⟨pow,range,inj,surj,coh⟩

theorem direct_to_compact (C : NewCore R F S z w gp ge) :
    CompactCore R F S z w gp ge := by
  refine ⟨C.zero,C.zeroSet,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.exclusion,C.exhaust,C.outside,?_⟩
  intro n m p q e H
  obtain ⟨pow,range,inj,surj,coh⟩ := C.transition n m p q e H
  refine ⟨pow,?_,coh⟩
  intro x y hx hy
  obtain ⟨Y,hY,heq⟩ := surj y hy
  exact ⟨⟨F x,⟨range x hx,rfl⟩,fun X hX => hX.2.symm⟩,
    ⟨Y,⟨hY,heq⟩,fun t ht => inj t Y ht.1 hY (ht.2.trans heq.symm)⟩⟩

theorem core_iff (hp : HasPairs R) :
    CompactCore R F S z w gp ge ↔ NewCore R F S z w gp ge :=
  ⟨fun C => compact_to_direct C hp,direct_to_compact⟩

/-- A literal expansion of the two restricted unique-existence quantifiers.
Variables 9 and 10 are x,y, 11 is the witness, 12 is its competitor. -/
def compactBijFO : A 9 :=
  .all (.all ((mem (v 9) (v 6) ⊓ mem (v 10) (v 7)).imp
    ((.ex (mem (v 11) (v 7) ⊓ (eq (f (v 9)) (v 11) ⊓
      .all ((mem (v 12) (v 7) ⊓ eq (f (v 9)) (v 12)).imp (eq (v 12) (v 11))))))
    ⊓ (.ex (mem (v 11) (v 6) ⊓ (eq (f (v 11)) (v 10) ⊓
      .all ((mem (v 12) (v 6) ⊓ eq (f (v 12)) (v 10)).imp (eq (v 12) (v 11)))))))))

def compactFO : A 4 :=
  (InternalSimple.guard.imp (InternalSimple.powerClause ⊓
    (compactBijFO ⊓ coherenceClause))).all.all.all.all.all

def compactBody : B 4 :=
  embed.onBoundedFormula InternalReduced.zeroFO ⊓ (isSet 0 ⊓
  (embed.onBoundedFormula InternalReduced.omegaFO ⊓ (embed.onBoundedFormula InternalReduced.leastFO ⊓
  (embed.onBoundedFormula InternalReduced.pDomainFO ⊓ (embed.onBoundedFormula InternalReduced.eDomainFO ⊓
  (embed.onBoundedFormula InternalReduced.pTotalFO ⊓ (embed.onBoundedFormula InternalReduced.eTotalFO ⊓
  (embed.onBoundedFormula InternalReduced.emptyFO ⊓ (embed.onBoundedFormula InternalReduced.distinctFO ⊓
  (embed.onBoundedFormula InternalTCObstruction.tcFO ⊓ (exhaustSetFO ⊓
  (embed.onBoundedFormula InternalReduced.outsideFO ⊓ embed.onBoundedFormula compactFO))))))))))))
def compactAx : B 0 := compactBody.ex.ex.ex.ex

local instance reduct [InternalSetSimplified.L.Structure M] : InternalReduced.L.Structure M := embed.reduct M

section Syntax
variable [InternalSetSimplified.L.Structure M]

@[simp] theorem eval_compact (z w gp ge : M) :
    sat compactFO ![z,w,gp,ge] ↔ CompactTransition (Rof M) (Fof M) w gp ge := by
  simp [compactFO,compactBijFO,InternalSimple.guard,InternalSimple.powerClause,
    coherenceClause,CompactTransition,CompactBijection,ExistsUnique,and_assoc,
    Rof,Fof,InternalReduced.Sub,Fin.snoc] <;> rfl

theorem eval_compact_body (z w gp ge : M) :
    sats compactBody ![z,w,gp,ge] ↔ CompactCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  simp only [compactBody,sats_inf,sats_lift,sats_isSet,Matrix.cons_val_zero,
    InternalReduced.eval_zero,InternalReduced.eval_omega,InternalReduced.eval_least,
    InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,InternalReduced.eval_pTotal,
    InternalReduced.eval_eTotal,InternalReduced.eval_empty,InternalReduced.eval_distinct,
    InternalTCObstruction.eval_tc,eval_exhaustSet,InternalReduced.eval_outside,eval_compact,
    Rof,Fof]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
  · intro h
    exact ⟨h.zero,h.zeroSet,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,
      h.distinct,h.exclusion,h.exhaust,h.outside,h.transition⟩

theorem eval_compact_hierarchy : M ⊨ compactAx ↔
    ∃ z w gp ge : M, CompactCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  rw [sentence_sats]
  simp only [compactAx,sats_ex]
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply exists_congr; intro gp
  apply exists_congr; intro ge
  have h : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) z) w) gp) ge =
      ![z,w,gp,ge] := by funext i; fin_cases i <;> rfl
  rw [h,eval_compact_body]

end Syntax

/-- The new literal theory changes only the hierarchy sentence. -/
inductive Axiom : B 0 → Prop where
  | ambient {φ} : FiniteAmbient φ → Axiom (embed.onBoundedFormula (ExactFO.pure φ))
  | ext : Axiom setExtFO
  | nonempty : Axiom nonemptySetFO
  | separation (n : ℕ) (φ : PureS (n+1)) : Axiom (sepFO φ)
  | replacement (n : ℕ) (φ : PureS (n+2)) : Axiom (repFO φ)
  | hierarchy : Axiom compactAx

def Theory : InternalSetSimplified.L.Theory := {σ | Axiom σ}

section Syntax
variable [InternalSetSimplified.L.Structure M]

theorem compact_to_previous (h : M ⊨ InternalSetCompact.Theory) :
    M ⊨ InternalSetSimplified.Theory := by
  have hp := eval_pairingSentence.1 ((eval_ambient _).1 (h.realize_of_mem _ (.ambient .pair)))
  constructor
  intro σ hσ
  cases hσ with
  | ambient hφ => exact h.realize_of_mem _ (.ambient hφ)
  | ext => exact h.realize_of_mem _ .ext
  | nonempty => exact h.realize_of_mem _ .nonempty
  | separation n φ => exact h.realize_of_mem _ (.separation n φ)
  | replacement n φ => exact h.realize_of_mem _ (.replacement n φ)
  | hierarchy =>
    obtain ⟨z,w,gp,ge,C⟩ := eval_compact_hierarchy.1 (h.realize_of_mem _ .hierarchy)
    exact eval_new_hierarchy.2 ⟨z,w,gp,ge,compact_to_direct C hp⟩

theorem previous_to_compact (h : M ⊨ InternalSetSimplified.Theory) :
    M ⊨ InternalSetCompact.Theory := by
  constructor
  intro σ hσ
  cases hσ with
  | ambient hφ => exact h.realize_of_mem _ (.ambient hφ)
  | ext => exact h.realize_of_mem _ .ext
  | nonempty => exact h.realize_of_mem _ .nonempty
  | separation n φ => exact h.realize_of_mem _ (.separation n φ)
  | replacement n φ => exact h.realize_of_mem _ (.replacement n φ)
  | hierarchy =>
    obtain ⟨z,w,gp,ge,C⟩ := eval_new_hierarchy.1 (h.realize_of_mem _ .hierarchy)
    exact eval_compact_hierarchy.2 ⟨z,w,gp,ge,direct_to_compact C⟩

/-- Same signature, same structure: genuine model-by-model equivalence. -/
theorem models_iff : (M ⊨ InternalSetCompact.Theory) ↔ (M ⊨ InternalSetSimplified.Theory) :=
  ⟨compact_to_previous,previous_to_compact⟩

/-- The prior classification theorem transfers to the compact presentation
for every choice of its internal witnesses. -/
theorem compact_classification (h : M ⊨ InternalSetCompact.Theory)
    {z w gp ge : M} (C : CompactCore (Rof M) (Fof M) (Sof M) z w gp ge) :
    (∀ x, (Sof M x ∧ ¬ ∃ v, Rof M v x) ↔ x = z) ∧
    (∀ n p, Rof M n w ∧ Edge (Rof M) gp n p → ¬ Rof M z p) ∧
    (∀ x, ¬ Sof M x ↔ ∃ n, (Rof M n w ∧ n ≠ z) ∧ Edge (Rof M) ge n x) := by
  have h' := compact_to_previous h
  have hp := eval_pairingSentence.1 ((new_ambient h') _ .pair)
  exact new_classification h' (compact_to_direct C hp)

end Syntax

theorem satisfiable_iff : InternalSetCompact.Theory.IsSatisfiable ↔ InternalSetSimplified.Theory.IsSatisfiable := by
  constructor
  · rintro ⟨N⟩
    letI : N ⊨ InternalSetSimplified.Theory := compact_to_previous (inferInstance : N ⊨ InternalSetCompact.Theory)
    exact FirstOrder.Language.Theory.Model.isSatisfiable N
  · rintro ⟨N⟩
    letI : N ⊨ InternalSetCompact.Theory := previous_to_compact (inferInstance : N ⊨ InternalSetSimplified.Theory)
    exact FirstOrder.Language.Theory.Model.isSatisfiable N

theorem tc_satisfiable_iff : InternalSetCompact.Theory.IsSatisfiable ↔ InternalTCConsistency.Theory.IsSatisfiable :=
  satisfiable_iff.trans InternalSetSimplified.satisfiable_iff

theorem boffa_to_compact (h : Marked.Rank.BoffaZF.IsSatisfiable) : InternalSetCompact.Theory.IsSatisfiable :=
  satisfiable_iff.2 (InternalSetSimplified.boffa_to_simplified h)

end StrictHomogeneity.RealEmpty.InternalSetCompact
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.compact_bijection_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.compact_tier_nonempty
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.core_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.eval_compact_hierarchy
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.models_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.tc_satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.boffa_to_compact
#print axioms StrictHomogeneity.RealEmpty.InternalSetCompact.compact_classification
