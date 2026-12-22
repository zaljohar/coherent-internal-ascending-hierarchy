import StrictHomogeneity.InternalTCConsistency

namespace StrictHomogeneity.RealEmpty.InternalSetSimplified
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (A Edge edge)
open CoherentTagged (Successor)
open InternalSimple (Transition)
open InternalTCObstruction (Desc Reach descF eval_descF desc_of_member desc_trans_member empty_descendant)
variable {M : Type}

structure Core (R : M → M → Prop) (F : M → M) (z w gp ge : M) : Prop where
  zero : ¬ ∃ v, R v z
  omega : R z w ∧ ∀ i, R i w → ∃ j, R j w ∧ Successor R i j
  least : ∀ a, (R z a ∧ ∀ i, R i a → ∃ j, R j a ∧ Successor R i j) → InternalReduced.Sub R w a
  pDomain : ∀ t, R t gp → ∃ n p, R n w ∧ InternalReduced.Ord R t n p
  eDomain : ∀ t, R t ge → ∃ n e, (R n w ∧ n ≠ z) ∧ InternalReduced.Ord R t n e
  pTotal : ∀ n, R n w → ∃ p, Edge R gp n p ∧ ∀ u, Edge R gp n u → u = p
  eTotal : ∀ n, R n w ∧ n ≠ z → ∃ e, Edge R ge n e ∧ ∀ u, Edge R ge n u → u = e
  empty : ∀ n e, (R n w ∧ n ≠ z) ∧ Edge R ge n e → ¬ ∃ v, R v e
  distinct : ∀ n m e, (R n w ∧ n ≠ z) ∧ ((R m w ∧ m ≠ z) ∧ (Edge R ge n e ∧ Edge R ge m e)) → n = m
  exclusion : ∀ n p x y, R n w ∧ (Edge R gp n p ∧ (R x p ∧ Desc R y x)) → ¬ R y p
  exhaust : ∀ x, (¬ ∃ v, R v x) → x = z ∨ ∃ n, (R n w ∧ n ≠ z) ∧ Edge R ge n x
  outside : ∀ x, (¬ ∃ n p, R n w ∧ Edge R gp n p ∧ R x p) → F x = x
  transition : Transition R F w gp ge

variable {R : M → M → Prop} {F : M → M} {z w gp ge : M}

theorem predecessor (C : Core R F z w gp ge) (hs : PureSeparation R) :
    ∀ m, R m w ∧ m ≠ z → ∃ n, R n w ∧ Successor R n m := by
  classical
  let φ : Fml Empty 3 := (Fml.equal (.var 2) (.var 0)).neg.imp
    (.ex ((Fml.mem (.var 3) (.var 1)).conj
      (.all ((Fml.mem (.var 4) (.var 2)).iff'
        ((Fml.mem (.var 4) (.var 3)).neg.imp (Fml.equal (.var 4) (.var 3)))))))
  obtain ⟨a,ha⟩ := hs 2 φ w ![z,w]
  have ha' (m : M) : R m a ↔ R m w ∧
      (m = z ∨ ∃ n, R n w ∧ Successor R n m) := by
    simp [φ,Fml.eval,Fml.eval_ex,Fml.eval_conj,Fml.eval_iff',Atom.eval,Fin.snoc] at ha
    rw [ha m]
    constructor
    · rintro ⟨hm,h⟩
      refine ⟨hm,?_⟩
      by_cases hz : m = z
      · exact Or.inl hz
      · obtain ⟨n,hn,hh⟩ := h hz
        exact Or.inr ⟨n,hn,fun x => (hh x).trans (by tauto)⟩
    · rintro ⟨hm,h|h⟩
      · exact ⟨hm,fun hn => False.elim (hn h)⟩
      · obtain ⟨n,hn,hh⟩ := h
        exact ⟨hm,fun _ => ⟨n,hn,fun x => (hh x).trans (by tauto)⟩⟩
  have hind : R z a ∧ ∀ n, R n a → ∃ m, R m a ∧ Successor R n m := by
    refine ⟨(ha' z).2 ⟨C.omega.1,Or.inl rfl⟩,?_⟩
    intro n hn
    obtain ⟨m,hm,hsucc⟩ := C.omega.2 n ((ha' n).1 hn).1
    exact ⟨m,(ha' m).2 ⟨hm,Or.inr ⟨n,((ha' n).1 hn).1,hsucc⟩⟩,hsucc⟩
  intro m hm
  exact ((ha' m).1 (C.least a hind m hm.1)).2.resolve_left hm.2

/-- The property of having a tier object above a fixed descendant is a
pure formula, so induction works on all internal indices. -/
theorem propagate (C : Core R F z w gp ge) (hp : HasPairs R) (hs : PureSeparation R)
    (d : M) (hbase : ∃ p x, Edge R gp z p ∧ R x p ∧ Reach R d x) :
    ∀ n, R n w → ∃ p x, Edge R gp n p ∧ R x p ∧ Reach R d x := by
  classical
  let ψ : Fml Empty 5 := (Marked.Rank.edgeF (.var 0) (.var 2) (.var 3)).conj
    ((Fml.mem (.var 4) (.var 3)).conj
    (Marked.Rank.disj (Fml.equal (.var 1) (.var 4)) (descF (.var 1) (.var 4))))
  let φ : Fml Empty 3 := ψ.ex.ex
  obtain ⟨a,ha⟩ := hs 2 φ w ![gp,d]
  have ha' (n : M) : R n a ↔ R n w ∧
      ∃ p x, Edge R gp n p ∧ R x p ∧ Reach R d x := by
    rw [ha n]
    simp [φ,ψ,Fml.eval_ex,Fml.eval_conj,Marked.Rank.eval_edgeF,Marked.Rank.eval_disj,
      eval_descF,Marked.Rank.Edge,Marked.Rank.IsOrdered,Marked.Rank.IsPair,
      InternalReduced.Edge,InternalReduced.Ord,InternalReduced.Pair,Reach,
      Fml.eval,Atom.eval,Fin.snoc]
  have hind : R z a ∧ ∀ n, R n a → ∃ m, R m a ∧ Successor R n m := by
    refine ⟨(ha' z).2 ⟨C.omega.1,hbase⟩,?_⟩
    intro n hn
    obtain ⟨hnw,p,x,hp',hx,hd⟩ := (ha' n).1 hn
    obtain ⟨m,hmw,hsm⟩ := C.omega.2 n hnw
    have hmz : m ≠ z := fun h => C.zero ⟨n,h ▸ (hsm n).2 (Or.inr rfl)⟩
    obtain ⟨q,hq,_⟩ := C.pTotal m hmw
    obtain ⟨e,he,_⟩ := C.eTotal m ⟨hmw,hmz⟩
    have hpow := (C.transition n m p q e ⟨hnw,hmw,hsm,hp',hq,he⟩).1
    let y := sing hp x
    have hy : R y q := (hpow y).2 (Or.inl ⟨⟨x,(sing_mem hp x x).2 rfl⟩,
      fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
    exact ⟨m,(ha' m).2 ⟨hmw,q,y,hq,hy,Or.inr (desc_trans_member hd ((sing_mem hp x x).2 rfl))⟩,hsm⟩
  intro n hn
  exact ((ha' n).1 (C.least a hind n hn)).2


theorem marker_not_reachable (C : Core R F z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) {p x d i : M} (hp' : Edge R gp z p) (hx : R x p)
    (hi : R i w) (hiz : i ≠ z) (hed : Edge R ge i d) (hreach : Reach R d x) : False := by
  obtain ⟨j,hj,hsj⟩ := predecessor C hs i ⟨hi,hiz⟩
  obtain ⟨r,y,hr,hy,hdy⟩ := propagate C hp hs d ⟨p,x,hp',hx,hreach⟩ j hj
  obtain ⟨t,ht,_⟩ := C.pTotal i hi
  have hpow := (C.transition j i r t d ⟨hj,hi,hsj,hr,ht,hed⟩).1
  have hdt : R d t := (hpow d).2 (Or.inr rfl)
  let u := sing hp y
  have hu : R u t := (hpow u).2 (Or.inl ⟨⟨y,(sing_mem hp y y).2 rfl⟩,
    fun v hv => (sing_mem hp y v).1 hv ▸ hy⟩)
  exact C.exclusion i t u d ⟨hi,ht,hu,desc_trans_member hdy ((sing_mem hp y y).2 rfl)⟩ hdt

theorem zero_reachable (C : Core R F z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    {p x : M} (hp' : Edge R gp z p) (hx : R x p) : Reach R z x := by
  have hself : ¬ Desc R x x := fun h => C.exclusion z p x x ⟨C.omega.1,hp',hx,h⟩ hx
  obtain ⟨d,hd,hr⟩ := empty_descendant hs hf x hself
  rcases C.exhaust d hd with rfl|⟨i,⟨hi,hiz⟩,he⟩
  · exact hr
  · exact False.elim (marker_not_reachable C hp hs hp' hx hi hiz he hr)

theorem zero_outside (C : Core R F z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a) :
    ∀ n p, R n w ∧ Edge R gp n p → ¬ R z p := by
  obtain ⟨p,hp',_⟩ := C.pTotal z C.omega.1
  obtain ⟨m,hm,hsm⟩ := C.omega.2 z C.omega.1
  have hmz : m ≠ z := fun h => C.zero ⟨z,h ▸ (hsm z).2 (Or.inr rfl)⟩
  obtain ⟨q,hq,_⟩ := C.pTotal m hm
  obtain ⟨e,he,_⟩ := C.eTotal m ⟨hm,hmz⟩
  have tr := C.transition z m p q e ⟨C.omega.1,hm,hsm,hp',hq,he⟩
  obtain ⟨x,hx,hfx⟩ := tr.2.2.1 e ((tr.1 e).2 (Or.inr rfl))
  let a := sing hp x
  have ha : R a q := (tr.1 a).2 (Or.inl ⟨⟨x,(sing_mem hp x x).2 rfl⟩,
    fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
  obtain ⟨y,hy,hfy⟩ := tr.2.2.1 a ha
  have hxy : x ≠ y := by
    intro h
    have hea : e = a := hfx.symm.trans (congrArg F h |>.trans hfy)
    exact C.empty m e ⟨⟨hm,hmz⟩,he⟩ ⟨x,hea.symm ▸ (sing_mem hp x x).2 rfl⟩
  have hbase : ∃ u, R u p ∧ u ≠ z := by
    by_cases h : x = z
    · exact ⟨y,hy,fun hyz => hxy (h.trans hyz.symm)⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨u,hu,huz⟩ := hbase
  have hreach := zero_reachable C hp hs hf hp' hu
  have hdesc : Desc R z u := hreach.resolve_left (Ne.symm huz)
  intro n t ⟨hn,ht⟩ hzt
  by_cases hnz : n = z
  · subst n
    have hpt : t = p := (C.pTotal z C.omega.1).choose_spec.2 t ht |>.trans
      ((C.pTotal z C.omega.1).choose_spec.2 p hp').symm
    subst t
    exact C.exclusion z p u z ⟨C.omega.1,hp',hu,hdesc⟩ hzt
  · obtain ⟨j,hj,hsj⟩ := predecessor C hs n ⟨hn,hnz⟩
    obtain ⟨r,b,hr,hb,hzb⟩ := propagate C hp hs z ⟨p,u,hp',hu,hreach⟩ j hj
    obtain ⟨d,hd,_⟩ := C.eTotal n ⟨hn,hnz⟩
    have hpow := (C.transition j n r t d ⟨hj,hn,hsj,hr,ht,hd⟩).1
    let c := sing hp b
    have hc : R c t := (hpow c).2 (Or.inl ⟨⟨b,(sing_mem hp b b).2 rfl⟩,
      fun v hv => (sing_mem hp b v).1 hv ▸ hb⟩)
    exact C.exclusion n t c z ⟨hn,ht,hc,desc_trans_member hzb ((sing_mem hp b b).2 rfl)⟩ hzt

/-- Direct image formulation: all successor tiers and all their elements. -/
def DirectTransition (R : M → M → Prop) (F : M → M) (w gp ge : M) : Prop :=
  ∀ n m p q e, R n w ∧ R m w ∧ Successor R n m ∧ Edge R gp n p ∧ Edge R gp m q ∧ Edge R ge m e →
    (∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e) ∧
    (∀ x, R x p → R (F x) q) ∧
    (∀ x y, R x p → R y p → F x = F y → x = y) ∧
    (∀ y, R y q → ∃ x, R x p ∧ F x = y) ∧
    (∀ y, R y q → ∀ u, R u (F y) ↔ ∃ x, R x y ∧ F x = u)

theorem tier_sub {p q e : M} (pow : ∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e)
    (he : ¬ ∃ v, R v e) {y : M} (hy : R y q) : InternalReduced.Sub R y p := by
  rcases (pow y).1 hy with h|rfl
  · exact h.2
  · intro x hx; exact False.elim (he ⟨x,hx⟩)

theorem direct_to_adj (hz : ¬ ∃ v, R v z)
    (he : ∀ n e, (R n w ∧ n ≠ z) ∧ Edge R ge n e → ¬ ∃ v, R v e)
    (h : DirectTransition R F w gp ge) : Transition R F w gp ge := by
  intro n m p q e H
  obtain ⟨hn,hm,hs,hp,hq,hed⟩ := H
  have hmz : m ≠ z := fun h => hz ⟨n,h ▸ (hs n).2 (Or.inr rfl)⟩
  obtain ⟨pow,range,inj,surj,coh⟩ := h n m p q e ⟨hn,hm,hs,hp,hq,hed⟩
  refine ⟨pow,range,surj,?_⟩
  intro x y ⟨hx,hy⟩
  constructor
  · intro hxy; exact (coh y hy (F x)).2 ⟨x,hxy,rfl⟩
  · intro hxy
    obtain ⟨t,ht,htf⟩ := (coh y hy (F x)).1 hxy
    have htx := inj t x (tier_sub pow (he m e ⟨⟨hm,hmz⟩,hed⟩) hy t ht) hx htf
    simpa [htx] using ht

theorem adj_to_direct (C : Core R F z w gp ge) (hp' : HasPairs R) :
    DirectTransition R F w gp ge := by
  intro n m p q e H
  obtain ⟨hn,hm,hs,hp,hq,he⟩ := H
  obtain ⟨pow,range,surj,adj⟩ := C.transition n m p q e ⟨hn,hm,hs,hp,hq,he⟩
  have hmz : m ≠ z := fun h => C.zero ⟨n,h ▸ (hs n).2 (Or.inr rfl)⟩
  refine ⟨pow,range,?_,surj,?_⟩
  · intro x y hx hy hxy
    let a := sing hp' x
    have ha : R a q := (pow a).2 (Or.inl ⟨⟨x,(sing_mem hp' x x).2 rfl⟩,
      fun t ht => (sing_mem hp' x t).1 ht ▸ hx⟩)
    have hh := (adj x a ⟨hx,ha⟩).1 ((sing_mem hp' x x).2 rfl)
    rw [hxy] at hh
    exact ((sing_mem hp' x y).1 ((adj y a ⟨hy,ha⟩).2 hh)).symm
  · intro y hy u
    constructor
    · intro hu
      obtain ⟨k,hk,hsk⟩ := C.omega.2 m hm
      have hkz : k ≠ z := fun h => C.zero ⟨m,h ▸ (hsk m).2 (Or.inr rfl)⟩
      obtain ⟨r,hr,_⟩ := C.pTotal k hk
      obtain ⟨d,hd,_⟩ := C.eTotal k ⟨hk,hkz⟩
      have tr := C.transition m k q r d ⟨hm,hk,hsk,hq,hr,hd⟩
      have huq := tier_sub tr.1 (C.empty k d ⟨⟨hk,hkz⟩,hd⟩) (tr.2.1 y hy) u hu
      obtain ⟨x,hx,rfl⟩ := surj u huq
      exact ⟨x,(adj x y ⟨hx,hy⟩).2 hu,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (adj x y ⟨tier_sub pow (C.empty m e ⟨⟨hm,hmz⟩,he⟩) hy x hx,hy⟩).1 hx

def SetPred (R : M → M → Prop) (z : M) (x : M) : Prop :=
  (∃ v, R v x) ∨ x = z

def SetExt (R : M → M → Prop) (S : M → Prop) : Prop :=
  ∀ x y, S x → S y → (∀ v, R v x ↔ R v y) → x = y

def NonemptyExt (R : M → M → Prop) : Prop :=
  ∀ x y, (∃ v, R v x) → (∀ v, R v x ↔ R v y) → x = y

theorem set_ext_iff (hz : ¬ ∃ v, R v z) :
    SetExt R (SetPred R z) ↔ NonemptyExt R := by
  constructor
  · intro h x y hx hxy
    obtain ⟨v,hv⟩ := hx
    exact h x y (Or.inl ⟨v,hv⟩) (Or.inl ⟨v,(hxy v).1 hv⟩) hxy
  · intro h x y hx hy hxy
    rcases hx with hx|rfl
    · exact h x y hx hxy
    · rcases hy with hy|rfl
      · obtain ⟨v,hv⟩ := hy
        exact False.elim (hz ⟨v,(hxy v).2 hv⟩)
      · rfl

theorem set_pred_forced {S : M → Prop} (hz : ¬ ∃ v, R v z) (hsz : S z)
    (hne : ∀ x, (∃ v, R v x) → S x) (hext : SetExt R S) :
    S = SetPred R z := by
  funext x; apply propext
  constructor
  · intro hx
    by_cases h : ∃ v, R v x
    · exact Or.inl h
    · exact Or.inr (hext x z hx hsz (fun v => ⟨fun hv => False.elim (h ⟨v,hv⟩),
          fun hv => False.elim (hz ⟨v,hv⟩)⟩))
  · rintro (h|rfl)
    · exact hne x h
    · exact hsz

theorem marker_not_set (C : Core R F z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    {n e : M} (hn : R n w) (hnz : n ≠ z) (he : Edge R ge n e) :
    ¬ SetPred R z e := by
  obtain ⟨j,hj,hjs⟩ := predecessor C hs n ⟨hn,hnz⟩
  obtain ⟨p,hp',_⟩ := C.pTotal j hj
  obtain ⟨q,hq,_⟩ := C.pTotal n hn
  have hem := C.empty n e ⟨⟨hn,hnz⟩,he⟩
  have heq := (C.transition j n p q e ⟨hj,hn,hjs,hp',hq,he⟩).1 e |>.2 (Or.inr rfl)
  rintro (h|rfl)
  · exact hem h
  · exact zero_outside C hp hs hf n q ⟨hn,hq⟩ heq

structure NewCore (R : M → M → Prop) (F : M → M) (S : M → Prop) (z w gp ge : M) : Prop where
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
  transition : DirectTransition R F w gp ge

theorem new_to_core {S : M → Prop} (C : NewCore R F S z w gp ge)
    (hne : ∀ x, (∃ v, R v x) → S x) (hext : SetExt R S) : Core R F z w gp ge := by
  refine ⟨C.zero,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,C.empty,C.distinct,
    C.exclusion,?_,C.outside,direct_to_adj C.zero C.empty C.transition⟩
  intro x hx
  by_cases h : S x
  · exact Or.inl (hext x z h C.zeroSet (fun v => ⟨fun hv => False.elim (hx ⟨v,hv⟩),
        fun hv => False.elim (C.zero ⟨v,hv⟩)⟩))
  · exact Or.inr (C.exhaust x h)

theorem core_to_new (C : Core R F z w gp ge) (hp : HasPairs R) :
    NewCore R F (SetPred R z) z w gp ge := by
  refine ⟨C.zero,Or.inr rfl,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.exclusion,?_,C.outside,adj_to_direct C hp⟩
  intro x hx
  exact (C.exhaust x (fun h => hx (Or.inl h))).resolve_left (fun h => hx (Or.inr h))

/-- All pure formulas, with Set admitted as an additional unary predicate.
The grammar does NOT have a constructor for F. -/
inductive PureS : ℕ → Type where
  | bot {n} : PureS n
  | equal {n} : Fin n → Fin n → PureS n
  | mem {n} : Fin n → Fin n → PureS n
  | isSet {n} : Fin n → PureS n
  | imp {n} : PureS n → PureS n → PureS n
  | all {n} : PureS (n+1) → PureS n

namespace PureS
def eval (R : M → M → Prop) (S : M → Prop) : {n : ℕ} → PureS n → (Fin n → M) → Prop
  | _, .bot, _ => False
  | _, .equal i j, v => v i = v j
  | _, .mem i j, v => R (v i) (v j)
  | _, .isSet i, v => S (v i)
  | _, .imp a b, v => eval R S a v → eval R S b v
  | _, .all a, v => ∀ x, eval R S a (Fin.snoc v x)

/-- Capture-free elimination of Set, using one free variable for the unique
empty set. This is syntax recursion, not a restriction to definable subsets
in the metatheory. -/
def erase : {n m : ℕ} → PureS n → (Fin n → Fin m) → Fin m → Fml Empty m
  | _, _, .bot, _, _ => .bot
  | _, _, .equal i j, s, _ => .equal (.var (s i)) (.var (s j))
  | _, _, .mem i j, s, _ => .mem (.var (s i)) (.var (s j))
  | _, m, .isSet i, s, z => Marked.Rank.disj
      (.ex (.mem (.var (Fin.last m)) (.var (s i).castSucc))) (.equal (.var (s i)) (.var z))
  | _, _, .imp a b, s, z => .imp (erase a s z) (erase b s z)
  | _, _, .all a, s, z => .all (erase a (StrictHomogeneity.extend s) z.castSucc)

theorem eval_erase {n : ℕ} (a : PureS n) : ∀ {m} (s : Fin n → Fin m) (zi : Fin m) (v : Fin m → M),
    (erase a s zi).eval R Empty.elim v ↔ a.eval R (SetPred R (v zi)) (v ∘ s) := by
  induction a with
  | bot => intros; rfl
  | equal => intros; rfl
  | mem => intros; rfl
  | isSet i =>
    intros
    simp [erase,eval,SetPred,Marked.Rank.eval_disj,Fml.eval,Atom.eval]
  | imp a b ia ib =>
    intro m s zi v
    simp only [erase, Fml.eval, eval, ia s zi v, ib s zi v]
  | all a ia =>
    intro m s zi v
    simp only [erase,Fml.eval,eval,ia,Fin.snoc_castSucc,snoc_comp_extend]

def translate {n} (a : PureS n) : Fml Empty (n+1) := erase a Fin.succ 0

theorem eval_translate {n} (a : PureS n) (z : M) (v : Fin n → M) :
    (translate a).eval R Empty.elim (Fin.cons z v) ↔ a.eval R (SetPred R z) v := by
  rw [translate,eval_erase]
  simp [Function.comp_def]

end PureS

def SetSeparation (R : M → M → Prop) (S : M → Prop) : Prop :=
  ∀ n (φ : PureS (n+1)) (a : M) (v : Fin n → M),
    ∃ b, S b ∧ ∀ x, R x b ↔ R x a ∧ φ.eval R S (Fin.snoc v x)

def SetReplacement (R : M → M → Prop) (S : M → Prop) : Prop :=
  ∀ n (φ : PureS (n+2)) (a : M) (v : Fin n → M),
    (∀ x, R x a → ∃! y, φ.eval R S (Fin.snoc (Fin.snoc v x) y)) →
    ∃ b, S b ∧ ∀ y, R y b ↔ ∃ x, R x a ∧ φ.eval R S (Fin.snoc (Fin.snoc v x) y)

def Ambient (R : M → M → Prop) : Prop :=
  ∀ φ, Exact.Ambient φ → φ.eval R Empty.elim Fin.elim0

theorem ambient_sep (h : Ambient R) : PureSeparation R :=
  fun n φ a v => (eval_separationOpen φ v a).1
    ((eval_closeAll _).1 (h _ (.separation n φ)) (Fin.snoc v a))

theorem ambient_rep (h : Ambient R) {n} (φ : Fml Empty (n+2)) (a : M) (v : Fin n → M)
    (hf : ∀ x, R x a → ∃! y, φ.eval R Empty.elim (Fin.snoc (Fin.snoc v x) y)) :
    ∃ b, ∀ y, R y b ↔ ∃ x, R x a ∧ φ.eval R Empty.elim (Fin.snoc (Fin.snoc v x) y) :=
  (ExactZF.eval_localConclusion φ v a).1
    (((eval_closeAll _).1 (h _ (.replacement n φ)) (Fin.snoc v a))
      ((ExactZF.eval_localFunctional φ v a).2 hf))

theorem set_witness (hz : ¬ ∃ v, R v z) {P : M → Prop}
    (h : ∃ b, ∀ x, R x b ↔ P x) : ∃ b, SetPred R z b ∧ ∀ x, R x b ↔ P x := by
  classical
  obtain ⟨b,hb⟩ := h
  by_cases hn : ∃ x, R x b
  · exact ⟨b,Or.inl hn,hb⟩
  · exact ⟨z,Or.inr rfl,fun x => ⟨fun hx => False.elim (hz ⟨x,hx⟩),
      fun hx => False.elim (hn ⟨x,(hb x).2 hx⟩)⟩⟩

theorem set_sep (h : Ambient R) (hz : ¬ ∃ v, R v z) : SetSeparation R (SetPred R z) := by
  intro n φ a v
  apply set_witness hz
  obtain ⟨b,hb⟩ := ambient_sep h (n+1) φ.translate a (Fin.cons z v)
  exact ⟨b,fun x => (hb x).trans (by rw [← Fin.cons_snoc_eq_snoc_cons,φ.eval_translate])⟩

theorem set_rep (h : Ambient R) (hz : ¬ ∃ v, R v z) : SetReplacement R (SetPred R z) := by
  intro n φ a v hf
  have he (x y : M) : φ.translate.eval R Empty.elim (Fin.snoc (Fin.snoc (Fin.cons z v) x) y) ↔
      φ.eval R (SetPred R z) (Fin.snoc (Fin.snoc v x) y) := by
    rw [← Fin.cons_snoc_eq_snoc_cons,← Fin.cons_snoc_eq_snoc_cons,φ.eval_translate]
  have ht : ∀ x, R x a → ∃! y, φ.translate.eval R Empty.elim
      (Fin.snoc (Fin.snoc (Fin.cons z v) x) y) := by
    intro x hx
    simpa only [he] using hf x hx
  obtain ⟨b,hb⟩ := ambient_rep h φ.translate a (Fin.cons z v) ht
  exact set_witness hz ⟨b,fun y => by simpa only [he] using hb y⟩


/-- The revised first-order signature. -/
inductive Rel : ℕ → Type where
  | membership : Rel 2
  | isSet : Rel 1

def L : Language where
  Functions := ExactFO.Fn Empty
  Relations := Rel

def embed : InternalReduced.L →ᴸ L where
  onFunction := fun {_} f => f
  onRelation := fun {_} r => by cases r; exact Rel.membership

abbrev B (n : ℕ) := L.BoundedFormula Empty n

def structureOn (R : M → M → Prop) (S : M → Prop) (F : M → M) : L.Structure M where
  funMap := fun f => by cases f with
    | named c => exact c.elim
    | shift => exact fun v => F (v 0)
  RelMap := fun r => by cases r with
    | membership => exact fun v => R (v 0) (v 1)
    | isSet => exact fun v => S (v 0)

local instance reduct [L.Structure M] : InternalReduced.L.Structure M := embed.reduct M
local instance expansion [L.Structure M] : embed.IsExpansionOn M where
  map_onFunction := by intros; rfl
  map_onRelation := by intros; rfl

section Syntax
variable [L.Structure M]

def Rof (M : Type) [L.Structure M] : M → M → Prop :=
  ExactFO.rel (C := Empty) M
def Fof (M : Type) [L.Structure M] : M → M :=
  ExactFO.shift (C := Empty) M
def Sof (M : Type) [L.Structure M] (x : M) : Prop :=
  Structure.RelMap (L := L) Rel.isSet ![x]

def sats {n} (a : B n) (v : Fin n → M) := a.Realize Empty.elim v

@[simp] theorem sats_lift {n} (a : A n) (v : Fin n → M) :
    sats (embed.onBoundedFormula a) v ↔ sat a v :=
  embed.realize_onBoundedFormula a

def isSet {n} (i : Fin n) : B n := .rel Rel.isSet (fun _ => .var (.inr i))

@[simp] theorem sats_isSet {n} (i : Fin n) (v : Fin n → M) :
    sats (isSet i) v ↔ Sof M (v i) := by
  change Structure.RelMap (L := L) Rel.isSet (fun _ : Fin 1 => v i) ↔ _
  have h : (fun _ : Fin 1 => v i) = ![v i] := by funext j; fin_cases j; rfl
  rw [h]; rfl

@[simp] theorem sats_all {n} (a : B (n+1)) (v : Fin n → M) :
    sats a.all v ↔ ∀ x, sats a (Fin.snoc v x) := Iff.rfl
@[simp] theorem sats_ex {n} (a : B (n+1)) (v : Fin n → M) :
    sats a.ex v ↔ ∃ x, sats a (Fin.snoc v x) := BoundedFormula.realize_ex
@[simp] theorem sats_inf {n} (a b : B n) (v : Fin n → M) :
    sats (a ⊓ b) v ↔ sats a v ∧ sats b v := BoundedFormula.realize_inf
@[simp] theorem sats_imp {n} (a b : B n) (v : Fin n → M) :
    sats (a.imp b) v ↔ (sats a v → sats b v) := Iff.rfl
@[simp] theorem sats_iff {n} (a b : B n) (v : Fin n → M) :
    sats (a.iff b) v ↔ (sats a v ↔ sats b v) := BoundedFormula.realize_iff
@[simp] theorem sats_not {n} (a : B n) (v : Fin n → M) :
    sats a.not v ↔ ¬ sats a v := Iff.rfl

theorem sentence_sats (a : B 0) : M ⊨ a ↔ sats a (Fin.elim0 : Fin 0 → M) := by
  rw [Sentence.Realize, Formula.Realize]
  have h : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have h2 : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [h,h2]; rfl

end Syntax

def injectClause : A 9 :=
  .all (.all ((mem (v 9) (v 6) ⊓ (mem (v 10) (v 6) ⊓ eq (f (v 9)) (f (v 10)))).imp
    (eq (v 9) (v 10))))
def coherenceClause : A 9 :=
  .all ((mem (v 9) (v 7)).imp (.all ((mem (v 10) (f (v 9))).iff
    (.ex (mem (v 11) (v 9) ⊓ eq (f (v 11)) (v 10))))))
def directFO : A 4 :=
  (InternalSimple.guard.imp (InternalSimple.powerClause ⊓ (InternalSimple.rangeClause ⊓
    (injectClause ⊓ (InternalSimple.surjClause ⊓ coherenceClause))))).all.all.all.all.all

def setExtFO : B 0 :=
  .all (.all ((isSet 0 ⊓ (isSet 1 ⊓ embed.onBoundedFormula
    (.all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1)))))).imp (embed.onBoundedFormula (eq (v 0) (v 1)))))
def nonemptySetFO : B 0 :=
  .all ((embed.onBoundedFormula (.ex (mem (v 1) (v 0)))).imp (isSet 0))
def exhaustSetFO : B 4 :=
  .all ((isSet 4).not.imp (embed.onBoundedFormula
    (.ex ((mem (v 5) (v 1) ⊓ (eq (v 5) (v 0)).not) ⊓ edge (v 3) (v 5) (v 4)))))

def hierarchyBody : B 4 :=
  embed.onBoundedFormula InternalReduced.zeroFO ⊓ (isSet 0 ⊓
  (embed.onBoundedFormula InternalReduced.omegaFO ⊓ (embed.onBoundedFormula InternalReduced.leastFO ⊓
  (embed.onBoundedFormula InternalReduced.pDomainFO ⊓ (embed.onBoundedFormula InternalReduced.eDomainFO ⊓
  (embed.onBoundedFormula InternalReduced.pTotalFO ⊓ (embed.onBoundedFormula InternalReduced.eTotalFO ⊓
  (embed.onBoundedFormula InternalReduced.emptyFO ⊓ (embed.onBoundedFormula InternalReduced.distinctFO ⊓
  (embed.onBoundedFormula InternalTCObstruction.tcFO ⊓ (exhaustSetFO ⊓
  (embed.onBoundedFormula InternalReduced.outsideFO ⊓ embed.onBoundedFormula directFO))))))))))))
def hierarchyAx : B 0 := hierarchyBody.ex.ex.ex.ex

section Syntax
variable [L.Structure M]

@[simp] theorem eval_direct (z w gp ge : M) :
    sat directFO ![z,w,gp,ge] ↔ DirectTransition (Rof M) (Fof M) w gp ge := by
  simp [directFO, InternalSimple.guard, InternalSimple.powerClause, InternalSimple.rangeClause,
    injectClause, InternalSimple.surjClause, coherenceClause, DirectTransition,
    Rof,Fof,InternalReduced.Sub,Fin.snoc] <;> rfl

theorem eval_setExt : M ⊨ setExtFO ↔ SetExt (Rof M) (Sof M) := by
  simp only [sentence_sats,setExtFO,sats_all,sats_imp,sats_inf,sats_isSet,sats_lift,sat_all,sat_iff,sat_mem,sat_eq,val_v,SetExt,Rof,Fin.snoc_last,Fin.snoc_castSucc]
  change (∀ x y : M, (Sof M x ∧ Sof M y ∧ (∀ u, Rof M u x ↔ Rof M u y)) → x = y) ↔ _
  constructor
  · intro h x y hx hy hh; exact h x y ⟨hx,hy,hh⟩
  · intro h x y ⟨hx,hy,hh⟩; exact h x y hx hy hh

theorem eval_nonemptySet : M ⊨ nonemptySetFO ↔ ∀ x, (∃ v, Rof M v x) → Sof M x := by
  simp only [sentence_sats,nonemptySetFO,sats_all,sats_imp,sats_isSet,sats_lift,sat_ex,sat_mem,val_v,Rof,Fin.snoc_last,Fin.snoc_castSucc]
  rfl

@[simp] theorem eval_exhaustSet (z w gp ge : M) :
    sats exhaustSetFO ![z,w,gp,ge] ↔ ∀ x, ¬ Sof M x →
      ∃ n, (Rof M n w ∧ n ≠ z) ∧ Edge (Rof M) ge n x := by
  simp only [exhaustSetFO,sats_all,sats_imp,sats_not,sats_isSet,sats_lift,sat_ex,sat_inf,sat_mem,sat_not,sat_eq,val_v,InternalReduced.sat_edge,Rof,Fin.snoc_last,Fin.snoc_castSucc] <;> rfl

theorem eval_new_body (z w gp ge : M) :
    sats hierarchyBody ![z,w,gp,ge] ↔ NewCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  simp only [hierarchyBody,sats_inf,sats_lift,sats_isSet,Matrix.cons_val_zero,
    InternalReduced.eval_zero,InternalReduced.eval_omega,InternalReduced.eval_least,
    InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,InternalReduced.eval_pTotal,
    InternalReduced.eval_eTotal,InternalReduced.eval_empty,InternalReduced.eval_distinct,
    InternalTCObstruction.eval_tc,eval_exhaustSet,InternalReduced.eval_outside,eval_direct,
    Rof,Fof]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
  · intro h
    exact ⟨h.zero,h.zeroSet,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,
      h.distinct,h.exclusion,h.exhaust,h.outside,h.transition⟩

theorem eval_new_hierarchy : M ⊨ hierarchyAx ↔
    ∃ z w gp ge : M, NewCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  rw [sentence_sats]
  simp only [hierarchyAx,sats_ex]
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply exists_congr; intro gp
  apply exists_congr; intro ge
  have h : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) z) w) gp) ge =
      ![z,w,gp,ge] := by funext i; fin_cases i <;> rfl
  rw [h,eval_new_body]

end Syntax


/-- Compile the whole pure Set grammar into the actual signature. -/
def PureS.compileAt : {n m : ℕ} → PureS n → (Fin n → Fin m) → B m
  | _, _, .bot, _ => .falsum
  | _, _, .equal i j, s => embed.onBoundedFormula (eq (v (s i)) (v (s j)))
  | _, _, .mem i j, s => embed.onBoundedFormula (ExactFO.mem (v (s i)) (v (s j)))
  | _, _, .isSet i, s => InternalSetSimplified.isSet (s i)
  | _, _, .imp a b, s => .imp (a.compileAt s) (b.compileAt s)
  | _, _, .all a, s => .all (a.compileAt (StrictHomogeneity.extend s))

def closeB : {n : ℕ} → B n → B 0
  | 0, a => a
  | n+1, a => closeB (n := n) a.all

def sepOpen {n} (φ : PureS (n+1)) : B (n+1) :=
  .ex (isSet (Fin.last (n+1)) ⊓ .all
    ((embed.onBoundedFormula (mem (v (Fin.last (n+2))) (v (Fin.last (n+1)).castSucc))).iff
      (embed.onBoundedFormula (mem (v (Fin.last (n+2))) (v (Fin.last n).castSucc.castSucc)) ⊓
        φ.compileAt (Fin.lastCases (Fin.last (n+2)) (fun i => i.castSucc.castSucc.castSucc)))))
def sepFO {n} (φ : PureS (n+1)) : B 0 := closeB (sepOpen φ)

def repFunctional {n} (φ : PureS (n+2)) : B (n+1) :=
  .all ((embed.onBoundedFormula (mem (v (Fin.last (n+1))) (v (Fin.last n).castSucc))).imp
    (.ex (φ.compileAt (ExactZF.withDomain n) ⊓
      .all ((φ.compileAt ((Fin.lastCases (Fin.last (n+3)) (fun i : Fin (n+2) => i.castSucc.castSucc)) ∘
        ExactZF.withDomain n)).imp
        (embed.onBoundedFormula (eq (v (Fin.last (n+3))) (v (Fin.last (n+2)).castSucc)))))))
def repConclusion {n} (φ : PureS (n+2)) : B (n+1) :=
  .ex (isSet (Fin.last (n+1)) ⊓ .all
    ((embed.onBoundedFormula (mem (v (Fin.last (n+2))) (v (Fin.last (n+1)).castSucc))).iff
      (.ex (embed.onBoundedFormula (mem (v (Fin.last (n+3))) (v (Fin.last n).castSucc.castSucc.castSucc)) ⊓
        φ.compileAt (Fin.lastCases (Fin.last (n+2)).castSucc
          (Fin.lastCases (Fin.last (n+3)) (fun i => i.castSucc.castSucc.castSucc.castSucc)))))))
def repFO {n} (φ : PureS (n+2)) : B 0 := closeB ((repFunctional φ).imp (repConclusion φ))

section Syntax
variable [L.Structure M]

theorem PureS.eval_compile {n} (φ : PureS n) : ∀ {m} (s : Fin n → Fin m) (v : Fin m → M),
    sats (φ.compileAt s) v ↔ φ.eval (Rof M) (Sof M) (v ∘ s) := by
  induction φ with
  | bot => intros; rfl
  | equal => intros; simp only [PureS.compileAt, PureS.eval,sats_lift,sat_eq,val_v,Function.comp_apply]
  | mem => intros; simp only [PureS.compileAt,PureS.eval,sats_lift,sat_mem,val_v,Function.comp_apply,Rof]
  | isSet => intros; simp only [PureS.compileAt,PureS.eval,sats_isSet,Function.comp_apply]
  | imp a b ia ib => intro m s v; simp only [PureS.compileAt,PureS.eval,sats_imp,ia,ib]
  | all a ia => intro m s v; simp only [PureS.compileAt,PureS.eval,sats_all,ia,snoc_comp_extend]

theorem eval_closeB {n} (φ : B n) : M ⊨ closeB φ ↔ ∀ v : Fin n → M, sats φ v := by
  induction n with
  | zero =>
    rw [closeB,sentence_sats]
    exact ⟨fun h v => Subsingleton.elim (Fin.elim0 : Fin 0 → M) v ▸ h,fun h => h _⟩
  | succ n ih =>
    rw [closeB,ih]
    simp only [sats_all]
    constructor
    · intro h v
      have hv : Fin.snoc (fun i => v i.castSucc) (v (Fin.last n)) = v := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [← hv]; exact h _ _
    · intro h v x; exact h _

theorem eval_sepOpen {n} (φ : PureS (n+1)) (v : Fin n → M) (a : M) :
    sats (sepOpen φ) (Fin.snoc v a) ↔
      ∃ b, Sof M b ∧ ∀ x, Rof M x b ↔ Rof M x a ∧ φ.eval (Rof M) (Sof M) (Fin.snoc v x) := by
  simp only [sepOpen,sats_ex,sats_inf,sats_all,sats_iff,sats_lift,sat_mem,val_v,sats_isSet,
    Fin.snoc_last,Fin.snoc_castSucc,PureS.eval_compile,Rof]
  have hv (b x : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc v a) b) x) ∘
        Fin.lastCases (Fin.last (n+2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
          Fin.snoc v x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hv]

theorem eval_repFunctional {n} (φ : PureS (n+2)) (p : Fin n → M) (a : M) :
    sats (repFunctional φ) (Fin.snoc p a) ↔
    ∀ x, Rof M x a → ∃! y, φ.eval (Rof M) (Sof M) (Fin.snoc (Fin.snoc p x) y) := by
  simp only [repFunctional,sats_all,sats_imp,sats_ex,sats_inf,sats_lift,sat_mem,sat_eq,val_v,
    PureS.eval_compile,Fin.snoc_last,Fin.snoc_castSucc,ExistsUnique,Rof]
  have h₁ (x y : M) : Fin.snoc (Fin.snoc (Fin.snoc p a) x) y ∘ ExactZF.withDomain n =
      Fin.snoc (Fin.snoc p x) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ExactZF.withDomain]
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [ExactZF.withDomain]
  have h₂ (x y z : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) z ∘
      (Fin.lastCases (Fin.last (n+3)) (fun i : Fin (n+2) => i.castSucc.castSucc) ∘ ExactZF.withDomain n)) =
      Fin.snoc (Fin.snoc p x) z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ExactZF.withDomain]
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [ExactZF.withDomain]
  simp only [h₁,h₂]

theorem eval_repConclusion {n} (φ : PureS (n+2)) (p : Fin n → M) (a : M) :
    sats (repConclusion φ) (Fin.snoc p a) ↔
    ∃ b, Sof M b ∧ ∀ y, Rof M y b ↔ ∃ x, Rof M x a ∧
      φ.eval (Rof M) (Sof M) (Fin.snoc (Fin.snoc p x) y) := by
  simp only [repConclusion,sats_ex,sats_inf,sats_all,sats_iff,sats_lift,sat_mem,val_v,sats_isSet,
    PureS.eval_compile,Fin.snoc_last,Fin.snoc_castSucc,Rof]
  have hv (b y x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) y) x ∘
      Fin.lastCases (Fin.last (n+2)).castSucc
        (Fin.lastCases (Fin.last (n+3))
          (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)) =
          Fin.snoc (Fin.snoc p x) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
  simp only [hv]

end Syntax


def atomIndex {n} : Atom Empty n → Fin n
  | .var i => i
  | .constant c => c.elim

def PureS.ofOld : {n : ℕ} → Fml Empty n → PureS n
  | _, .bot => .bot
  | _, .equal a b => .equal (atomIndex a) (atomIndex b)
  | _, .mem a b => .mem (atomIndex a) (atomIndex b)
  | _, .imp a b => .imp (ofOld a) (ofOld b)
  | _, .all a => .all (ofOld a)

theorem atomIndex_eval {n} (a : Atom Empty n) (v : Fin n → M) :
    v (atomIndex a) = a.eval Empty.elim v := by
  cases a with
  | var => rfl
  | constant c => exact c.elim

theorem PureS.eval_ofOld {n} (φ : Fml Empty n) (S : M → Prop) (v : Fin n → M) :
    (PureS.ofOld φ).eval R S v ↔ φ.eval R Empty.elim v := by
  induction φ with
  | bot => rfl
  | equal a b => change (v (atomIndex a) = v (atomIndex b)) ↔ _; simp only [atomIndex_eval,Fml.eval]
  | mem a b => change R (v (atomIndex a)) (v (atomIndex b)) ↔ _; simp only [atomIndex_eval,Fml.eval]
  | imp a b ia ib => simp [PureS.ofOld,PureS.eval,Fml.eval,ia,ib]
  | all a ia => simp [PureS.ofOld,PureS.eval,Fml.eval,ia]

/-- Exactly the finite ambient axioms in the previous theory. Their ordinary
set-existence forms are recovered using the unique empty set for empty results. -/
inductive FiniteAmbient : Fml Empty 0 → Prop where
  | empty : FiniteAmbient emptySentence
  | pair : FiniteAmbient pairingSentence
  | union : FiniteAmbient CoherentTagged.unionSentence
  | power : FiniteAmbient powerSetSentence
  | infinity : FiniteAmbient ExactZF.infinitySentence
  | foundation : FiniteAmbient foundationSentence

theorem FiniteAmbient.old {φ} (h : FiniteAmbient φ) : Exact.Ambient φ := by
  cases h <;> constructor

inductive Axiom : B 0 → Prop where
  | ambient {φ} : FiniteAmbient φ → Axiom (embed.onBoundedFormula (ExactFO.pure φ))
  | ext : Axiom setExtFO
  | nonempty : Axiom nonemptySetFO
  | separation (n : ℕ) (φ : PureS (n+1)) : Axiom (sepFO φ)
  | replacement (n : ℕ) (φ : PureS (n+2)) : Axiom (repFO φ)
  | hierarchy : Axiom hierarchyAx

def Theory : L.Theory := {σ | Axiom σ}

section Syntax
variable [L.Structure M]

theorem eval_ambient (φ : Fml Empty 0) :
    M ⊨ embed.onBoundedFormula (ExactFO.pure φ) ↔ φ.eval (Rof M) Empty.elim Fin.elim0 := by
  rw [sentence_sats,sats_lift]
  exact (ExactFO.sentence_eval _).symm.trans (ExactFO.eval_pure φ)

theorem eval_sep_schema : (∀ n (φ : PureS (n+1)), M ⊨ sepFO φ) ↔ SetSeparation (Rof M) (Sof M) := by
  constructor
  · intro h n φ a v
    exact (eval_sepOpen φ v a).1 ((eval_closeB _).1 (h n φ) (Fin.snoc v a))
  · intro h n φ
    apply (eval_closeB _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    exact (eval_sepOpen φ p a).2 (h n φ a p)

theorem eval_rep_schema : (∀ n (φ : PureS (n+2)), M ⊨ repFO φ) ↔ SetReplacement (Rof M) (Sof M) := by
  constructor
  · intro h n φ a v hf
    exact (eval_repConclusion φ v a).1
      (((eval_closeB _).1 (h n φ) (Fin.snoc v a)) ((eval_repFunctional φ v a).2 hf))
  · intro h n φ
    apply (eval_closeB _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    intro hh
    exact (eval_repConclusion φ p a).2 (h n φ a p ((eval_repFunctional φ p a).1 hh))

theorem new_ambient (h : M ⊨ Theory) : Ambient (Rof M) := by
  have ha : ∀ φ, FiniteAmbient φ → φ.eval (Rof M) Empty.elim Fin.elim0 :=
    fun φ hφ => (eval_ambient φ).1 (h.realize_of_mem _ (.ambient hφ))
  have hs := eval_sep_schema.1 (fun n φ => h.realize_of_mem _ (.separation n φ))
  have hr := eval_rep_schema.1 (fun n φ => h.realize_of_mem _ (.replacement n φ))
  intro φ hφ
  cases hφ with
  | empty => exact ha _ .empty
  | pair => exact ha _ .pair
  | union => exact ha _ .union
  | power => exact ha _ .power
  | infinity => exact ha _ .infinity
  | foundation => exact ha _ .foundation
  | separation n ψ =>
    apply (eval_closeAll _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    apply (eval_separationOpen ψ p a).2
    obtain ⟨b,_,hb⟩ := hs n (PureS.ofOld ψ) a p
    exact ⟨b,fun x => by simpa only [PureS.eval_ofOld] using hb x⟩
  | replacement n ψ =>
    apply (eval_closeAll _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    intro hh
    apply (ExactZF.eval_localConclusion ψ p a).2
    have hfun := (ExactZF.eval_localFunctional ψ p a).1 hh
    obtain ⟨b,_,hb⟩ := hr n (PureS.ofOld ψ) a p (by simpa only [PureS.eval_ofOld] using hfun)
    exact ⟨b,fun y => by simpa only [PureS.eval_ofOld] using hb y⟩

end Syntax

section Old
variable [InternalReduced.L.Structure M]

theorem old_body (z w gp ge : M) :
    sat InternalTCConsistency.body ![z,w,gp,ge] ↔
    Core (ExactFO.rel (C := Empty) M) (ExactFO.shift (C := Empty) M) z w gp ge ∧
      ∀ n p, ExactFO.rel (C := Empty) M n w ∧ Edge (ExactFO.rel (C := Empty) M) gp n p →
        ¬ ExactFO.rel (C := Empty) M z p := by
  simp only [InternalTCConsistency.body,sat_inf,InternalReduced.eval_zero,
    InternalReduced.eval_omega,InternalReduced.eval_least,InternalReduced.eval_pDomain,
    InternalReduced.eval_eDomain,InternalReduced.eval_pTotal,InternalReduced.eval_eTotal,
    InternalReduced.eval_empty,InternalReduced.eval_distinct,InternalTCObstruction.eval_tc,
    InternalTCConsistency.eval_exhaust,InternalTCConsistency.eval_zeroOutside,InternalReduced.eval_outside,
    InternalSimple.eval_transition]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨⟨a,b,c,d,e,f,g,h,i,j,k,m,n⟩,l⟩
  · rintro ⟨h,l⟩
    exact ⟨h.zero,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,
      h.distinct,h.exclusion,h.exhaust,l,h.outside,h.transition⟩

theorem old_hierarchy :
    M ⊨ InternalTCConsistency.hierarchyAx ↔
    ∃ z w gp ge : M, Core (ExactFO.rel (C := Empty) M) (ExactFO.shift (C := Empty) M) z w gp ge ∧
      ∀ n p, ExactFO.rel (C := Empty) M n w ∧ Edge (ExactFO.rel (C := Empty) M) gp n p →
        ¬ ExactFO.rel (C := Empty) M z p := by
  rw [ExactFO.sentence_eval]
  simp only [InternalTCConsistency.hierarchyAx,sat_ex]
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply exists_congr; intro gp
  apply exists_congr; intro ge
  have h : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) z) w) gp) ge =
      ![z,w,gp,ge] := by funext i; fin_cases i <;> rfl
  rw [h,old_body]

theorem old_ambient (h : M ⊨ InternalTCConsistency.Theory) :
    Ambient (ExactFO.rel (C := Empty) M) :=
  fun φ ha => (eval_pure φ).1 (h.realize_of_mem _ (.ambient ha))

end Old

section Syntax
variable [L.Structure M]

/-- Reduct to the *actual* prior TC theory. -/
theorem new_to_old (h : M ⊨ Theory) : M ⊨ InternalTCConsistency.Theory := by
  have ha := new_ambient h
  have he := eval_setExt.1 (h.realize_of_mem _ .ext)
  have hn := eval_nonemptySet.1 (h.realize_of_mem _ .nonempty)
  obtain ⟨z,w,gp,ge,C⟩ := eval_new_hierarchy.1 (h.realize_of_mem _ .hierarchy)
  have D := new_to_core C hn he
  have hS := set_pred_forced C.zero C.zeroSet hn he
  have he' : NonemptyExt (Rof M) := (set_ext_iff C.zero).1 (hS ▸ he)
  have hp := eval_pairingSentence.1 (ha _ .pair)
  have hf := eval_foundationSentence.1 (ha _ .foundation)
  constructor
  intro σ hσ
  cases hσ with
  | ambient hφ => exact (eval_pure _).2 (ha _ hφ)
  | ext => exact InternalReduced.ext_eval.2 he'
  | hierarchy =>
    exact old_hierarchy.2 ⟨z,w,gp,ge,D,zero_outside D hp (ambient_sep ha) hf⟩

end Syntax

/-- Same carrier, membership and external F, with a definitional Set expansion. -/
theorem old_to_new [InternalReduced.L.Structure M] (h : M ⊨ InternalTCConsistency.Theory) :
    ∃ z : M, @FirstOrder.Language.Theory.Model L M
      (structureOn (ExactFO.rel (C := Empty) M) (SetPred (ExactFO.rel (C := Empty) M) z)
        (ExactFO.shift (C := Empty) M)) InternalSetSimplified.Theory := by
  obtain ⟨z,w,gp,ge,C,hout⟩ := old_hierarchy.1 (h.realize_of_mem _ .hierarchy)
  have ha := old_ambient h
  have he := InternalReduced.ext_eval.1 (h.realize_of_mem _ .ext)
  have hp := eval_pairingSentence.1 (ha _ .pair)
  have D := core_to_new C hp
  refine ⟨z,?_⟩
  letI := structureOn (ExactFO.rel (C := Empty) M) (SetPred (ExactFO.rel (C := Empty) M) z)
    (ExactFO.shift (C := Empty) M)
  constructor
  intro σ hσ
  cases hσ with
  | ambient hφ => exact (eval_ambient _).2 (ha _ hφ.old)
  | ext => exact eval_setExt.2 ((set_ext_iff C.zero).2 he)
  | nonempty => exact eval_nonemptySet.2 (fun _ hx => Or.inl hx)
  | separation n φ => exact eval_sep_schema.2 (set_sep ha C.zero) n φ
  | replacement n φ => exact eval_rep_schema.2 (set_rep ha C.zero) n φ
  | hierarchy => exact eval_new_hierarchy.2 ⟨z,w,gp,ge,D⟩

theorem satisfiable_iff : InternalSetSimplified.Theory.IsSatisfiable ↔ InternalTCConsistency.Theory.IsSatisfiable := by
  constructor
  · rintro ⟨N⟩
    letI : InternalReduced.L.Structure N := embed.reduct N
    letI : N ⊨ InternalTCConsistency.Theory := new_to_old (inferInstance : N ⊨ Theory)
    exact FirstOrder.Language.Theory.Model.isSatisfiable N
  · rintro ⟨N⟩
    obtain ⟨z,h⟩ := old_to_new (inferInstance : N ⊨ InternalTCConsistency.Theory)
    letI := structureOn (ExactFO.rel (C := Empty) N) (SetPred (ExactFO.rel (C := Empty) N) z)
      (ExactFO.shift (C := Empty) N)
    letI : N ⊨ Theory := h
    exact FirstOrder.Language.Theory.Model.isSatisfiable N

theorem boffa_to_simplified (h : Marked.Rank.BoffaZF.IsSatisfiable) : InternalSetSimplified.Theory.IsSatisfiable :=
  satisfiable_iff.2 (InternalTCConsistency.boffa_to_revised h)


section Syntax
variable [L.Structure M]

/-- The exact classification is a theorem of the new theory itself, for every
choice of its internal hierarchy witnesses (not just the constructed model). -/
theorem new_classification (h : M ⊨ InternalSetSimplified.Theory)
    {z w gp ge : M} (C : NewCore (Rof M) (Fof M) (Sof M) z w gp ge) :
    (∀ x, (Sof M x ∧ ¬ ∃ v, Rof M v x) ↔ x = z) ∧
    (∀ n p, Rof M n w ∧ Edge (Rof M) gp n p → ¬ Rof M z p) ∧
    (∀ x, ¬ Sof M x ↔ ∃ n, (Rof M n w ∧ n ≠ z) ∧ Edge (Rof M) ge n x) := by
  have ha := new_ambient h
  have he := eval_setExt.1 (h.realize_of_mem _ .ext)
  have hn := eval_nonemptySet.1 (h.realize_of_mem _ .nonempty)
  have D := new_to_core C hn he
  have hS := set_pred_forced C.zero C.zeroSet hn he
  have hp := eval_pairingSentence.1 (ha _ .pair)
  have hf := eval_foundationSentence.1 (ha _ .foundation)
  refine ⟨?_,zero_outside D hp (ambient_sep ha) hf,?_⟩
  · intro x
    rw [hS]
    constructor
    · rintro ⟨hx,hem⟩
      exact hx.resolve_left hem
    · rintro rfl
      exact ⟨Or.inr rfl,C.zero⟩
  · intro x
    constructor
    · exact C.exhaust x
    · rintro ⟨n,⟨hnw,hnz⟩,hed⟩
      rw [hS]
      exact marker_not_set D hp (ambient_sep ha) hf hnw hnz hed

end Syntax

end StrictHomogeneity.RealEmpty.InternalSetSimplified
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.zero_outside
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.marker_not_set
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.new_to_old
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.old_to_new
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.boffa_to_simplified
#print axioms StrictHomogeneity.RealEmpty.InternalSetSimplified.new_classification
