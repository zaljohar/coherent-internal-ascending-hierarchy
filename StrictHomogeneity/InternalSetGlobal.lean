import StrictHomogeneity.InternalSetCompact

namespace StrictHomogeneity.RealEmpty.InternalSetGlobal
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (A Edge edge)
open CoherentTagged (Successor)
open InternalTCObstruction (Desc Reach descF eval_descF desc_trans_member)
open InternalSetSimplified
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {M : Type}
variable {R : M → M → Prop} {F : M → M} {S : M → Prop} {z w gp ge : M}

def PowerLaw (R : M → M → Prop) (w gp ge : M) : Prop :=
  ∀ n m p q e, R n w ∧ R m w ∧ Successor R n m ∧ Edge R gp n p ∧ Edge R gp m q ∧ Edge R ge m e →
    ∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e

/-- The shift-free fragment needed for tier disjointness. -/
structure PowerCore (R : M → M → Prop) (z w gp ge : M) : Prop where
  zero : ¬ ∃ v, R v z
  omega : R z w ∧ ∀ i, R i w → ∃ j, R j w ∧ Successor R i j
  least : ∀ a, (R z a ∧ ∀ i, R i a → ∃ j, R j a ∧ Successor R i j) → InternalReduced.Sub R w a
  pTotal : ∀ n, R n w → ∃ p, Edge R gp n p ∧ ∀ u, Edge R gp n u → u = p
  eTotal : ∀ n, R n w ∧ n ≠ z → ∃ e, Edge R ge n e ∧ ∀ u, Edge R ge n u → u = e
  empty : ∀ n e, (R n w ∧ n ≠ z) ∧ Edge R ge n e → ¬ ∃ v, R v e
  distinct : ∀ n m e, (R n w ∧ n ≠ z) ∧ ((R m w ∧ m ≠ z) ∧ (Edge R ge n e ∧ Edge R ge m e)) → n = m
  exclusion : ∀ n p x y, R n w ∧ (Edge R gp n p ∧ (R x p ∧ Desc R y x)) → ¬ R y p
  power : PowerLaw R w gp ge

theorem predecessor (C : PowerCore R z w gp ge) (hs : PureSeparation R) :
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

theorem propagate (C : PowerCore R z w gp ge) (hp : HasPairs R) (hs : PureSeparation R)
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
    have hpow := C.power n m p q e ⟨hnw,hmw,hsm,hp',hq,he⟩
    let y := sing hp x
    have hy : R y q := (hpow y).2 (Or.inl ⟨⟨x,(sing_mem hp x x).2 rfl⟩,
      fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
    exact ⟨m,(ha' m).2 ⟨hmw,q,y,hq,hy,Or.inr (desc_trans_member hd ((sing_mem hp x x).2 rfl))⟩,hsm⟩
  intro n hn
  exact ((ha' n).1 (C.least a hind n hn)).2


/-- An element of the base tier cannot lie in any positive tier. -/
theorem base_disjoint (C : PowerCore R z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) {p q x i : M} (hp' : Edge R gp z p)
    (hx : R x p) (hi : R i w) (hiz : i ≠ z) (hq : Edge R gp i q) (hxq : R x q) : False := by
  obtain ⟨j,hj,hsj⟩ := predecessor C hs i ⟨hi,hiz⟩
  obtain ⟨r,y,hr,hy,hdy⟩ := propagate C hp hs x ⟨p,x,hp',hx,Or.inl rfl⟩ j hj
  obtain ⟨d,hd,_⟩ := C.eTotal i ⟨hi,hiz⟩
  have hpow := C.power j i r q d ⟨hj,hi,hsj,hr,hq,hd⟩
  let u := sing hp y
  have hu : R u q := (hpow u).2 (Or.inl ⟨⟨y,(sing_mem hp y y).2 rfl⟩,
    fun v hv => (sing_mem hp y v).1 hv ▸ hy⟩)
  exact C.exclusion i q u x ⟨hi,hq,hu,desc_trans_member hdy ((sing_mem hp y y).2 rfl)⟩ hxq

def DisjointTiers (R : M → M → Prop) (w gp : M) : Prop :=
  ∀ n m p q x, R n w → R m w → Edge R gp n p → Edge R gp m q → R x p → R x q → n = m

/-- Full pairwise disjointness, proved by pure internal induction on the
first index. The second index is universally quantified in the induction
formula. No external standardness or F-containing induction is assumed. -/
theorem tier_disjoint (C : PowerCore R z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) (hext : NonemptyExt R) : DisjointTiers R w gp := by
  classical
  let ψ : Fml Empty 7 :=
    ((Fml.mem (.var 3) (.var 1)).conj
      ((Marked.Rank.edgeF (.var 0) (.var 2) (.var 4)).conj
       ((Marked.Rank.edgeF (.var 0) (.var 3) (.var 5)).conj
        ((Fml.mem (.var 6) (.var 4)).conj (Fml.mem (.var 6) (.var 5)))))).imp
      (Fml.equal (.var 2) (.var 3))
  let φ : Fml Empty 3 := ψ.all.all.all.all
  obtain ⟨a,ha⟩ := hs 2 φ w ![gp,w]
  have ha' (n : M) : R n a ↔ R n w ∧
      ∀ m p q x, R m w → Edge R gp n p → Edge R gp m q → R x p → R x q → n = m := by
    rw [ha n]
    simp [φ,ψ,Fml.eval,Fml.eval_conj,Marked.Rank.eval_edgeF,
      Marked.Rank.Edge,Marked.Rank.IsOrdered,Marked.Rank.IsPair,
      InternalReduced.Edge,InternalReduced.Ord,InternalReduced.Pair,Atom.eval,Fin.snoc]
  have hind : R z a ∧ ∀ n, R n a → ∃ m, R m a ∧ Successor R n m := by
    refine ⟨(ha' z).2 ⟨C.omega.1,?_⟩,?_⟩
    · intro m p q x hm hp' hq hx hxq
      by_contra h
      exact base_disjoint C hp hs hp' hx hm (Ne.symm h) hq hxq
    · intro n hn
      obtain ⟨hnw,hIH⟩ := (ha' n).1 hn
      obtain ⟨i,hi,hsi⟩ := C.omega.2 n hnw
      have hiz : i ≠ z := fun h => C.zero ⟨n,h ▸ (hsi n).2 (Or.inr rfl)⟩
      refine ⟨i,(ha' i).2 ⟨hi,?_⟩,hsi⟩
      intro m p q x hm hp' hq hx hxq
      by_cases hmz : m = z
      · subst m
        exact False.elim (base_disjoint C hp hs hq hxq hi hiz hp' hx)
      obtain ⟨j,hj,hsj⟩ := predecessor C hs m ⟨hm,hmz⟩
      obtain ⟨r,hr,_⟩ := C.pTotal n hnw
      obtain ⟨t,ht,_⟩ := C.pTotal j hj
      obtain ⟨e,he,_⟩ := C.eTotal i ⟨hi,hiz⟩
      obtain ⟨d,hd,_⟩ := C.eTotal m ⟨hm,hmz⟩
      have pow := C.power n i r p e ⟨hnw,hi,hsi,hr,hp',he⟩
      have pow' := C.power j m t q d ⟨hj,hm,hsj,ht,hq,hd⟩
      rcases (pow x).1 hx with ⟨hne,hsub⟩|hxe
      · rcases (pow' x).1 hxq with ⟨_,hsub'⟩|hxd
        · obtain ⟨v,hv⟩ := hne
          have hnj := hIH j r t v hj hr ht (hsub v hv) (hsub' v hv)
          exact InternalReduced.succ_unique hext hsi (hnj.symm ▸ hsj)
        · exact False.elim (C.empty m d ⟨⟨hm,hmz⟩,hd⟩ (hxd ▸ hne))
      · rcases (pow' x).1 hxq with ⟨hne,_⟩|hxd
        · exact False.elim (C.empty i e ⟨⟨hi,hiz⟩,he⟩ (hxe ▸ hne))
        · have hed := hxe.symm.trans hxd
          exact C.distinct i m e ⟨⟨hi,hiz⟩,⟨hm,hmz⟩,he,hed.symm ▸ hd⟩
  intro n m p q x hn hm hp' hq hx hxq
  exact ((ha' n).1 (C.least a hind n hn)).2 m p q x hm hp' hq hx hxq

/-- Only restricted surjectivity and coherence, in addition to the power
law. Global injectivity is a separate conjunct of the hierarchy sentence. -/
def GlobalTransition (R : M → M → Prop) (F : M → M) (w gp ge : M) : Prop :=
  ∀ n m p q e, R n w ∧ R m w ∧ Successor R n m ∧ Edge R gp n p ∧ Edge R gp m q ∧ Edge R ge m e →
    (∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e) ∧
    (∀ y, R y q → ∃ x, R x p ∧ F x = y) ∧
    (∀ y, R y q → ∀ u, R u (F y) ↔ ∃ x, R x y ∧ F x = u)

structure GlobalCore (R : M → M → Prop) (F : M → M) (S : M → Prop) (z w gp ge : M) : Prop where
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
  injective : Function.Injective F
  transition : GlobalTransition R F w gp ge


def power_of_global (C : GlobalCore R F S z w gp ge) : PowerCore R z w gp ge :=
  ⟨C.zero,C.omega,C.least,C.pTotal,C.eTotal,C.empty,C.distinct,C.exclusion,
    fun n m p q e H => (C.transition n m p q e H).1⟩

def power_of_direct (C : NewCore R F S z w gp ge) : PowerCore R z w gp ge :=
  ⟨C.zero,C.omega,C.least,C.pTotal,C.eTotal,C.empty,C.distinct,C.exclusion,
    fun n m p q e H => (C.transition n m p q e H).1⟩

theorem nonempty_ext_of_set (hne : ∀ x, (∃ v, R v x) → S x) (he : SetExt R S) :
    NonemptyExt R := by
  intro x y hx hxy
  obtain ⟨u,hu⟩ := hx
  exact he x y (hne x ⟨u,hu⟩) (hne y ⟨u,(hxy u).1 hu⟩) hxy

/-- The missing forward range follows without any additional shift axiom. -/
theorem global_forward (C : GlobalCore R F S z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) (he : NonemptyExt R) :
    ∀ n i p q e, R n w ∧ R i w ∧ Successor R n i ∧ Edge R gp n p ∧ Edge R gp i q ∧ Edge R ge i e →
    ∀ x, R x p → R (F x) q := by
  classical
  have hdis := tier_disjoint (power_of_global C) hp hs he
  intro n i p q e H x hx
  obtain ⟨hn,hi,hsi,hp',hq,hed⟩ := H
  have hHier : ∃ m r, R m w ∧ Edge R gp m r ∧ R (F x) r := by
    by_contra h
    have hfx := C.outside (F x) h
    have heq : F x = x := C.injective hfx
    exact h ⟨n,p,hn,hp',heq.symm ▸ hx⟩
  obtain ⟨m,r,hm,hr,hfr⟩ := hHier
  obtain ⟨pow,_,coh⟩ := C.transition n i p q e ⟨hn,hi,hsi,hp',hq,hed⟩
  let a := sing hp x
  have hxa : R x a := (sing_mem hp x x).2 rfl
  have haq : R a q := (pow a).2 (Or.inl ⟨⟨x,hxa⟩,fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
  obtain ⟨k,hk,hsk⟩ := C.omega.2 m hm
  have hkz : k ≠ z := fun h => C.zero ⟨m,h ▸ (hsk m).2 (Or.inr rfl)⟩
  obtain ⟨t,ht,_⟩ := C.pTotal k hk
  obtain ⟨d,hd,_⟩ := C.eTotal k ⟨hk,hkz⟩
  obtain ⟨pow',surj',_⟩ := C.transition m k r t d ⟨hm,hk,hsk,hr,ht,hd⟩
  let b := sing hp (F x)
  have hfb : R (F x) b := (sing_mem hp (F x) (F x)).2 rfl
  have hbt : R b t := (pow' b).2 (Or.inl ⟨⟨F x,hfb⟩,
    fun v hv => (sing_mem hp (F x) v).1 hv ▸ hfr⟩)
  have hfab : F a = b := by
    apply he _ _ ⟨F x,(coh a haq (F x)).2 ⟨x,hxa,rfl⟩⟩
    intro u
    rw [coh a haq u,sing_mem hp]
    constructor
    · rintro ⟨v,hv,heq⟩
      exact heq.symm.trans (congrArg F ((sing_mem hp x v).1 hv))
    · intro hu
      exact ⟨x,hxa,hu.symm⟩
  obtain ⟨v,hvr,hfv⟩ := surj' b hbt
  have hva : v = a := C.injective (hfv.trans hfab.symm)
  have hmi := hdis m i r q a hm hi hr hq (hva ▸ hvr) haq
  subst m
  obtain ⟨p',_,huniq⟩ := C.pTotal i hi
  have hrq := (huniq r hr).trans (huniq q hq).symm
  exact hrq ▸ hfr

theorem global_to_direct (C : GlobalCore R F S z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) (he : NonemptyExt R) : NewCore R F S z w gp ge := by
  refine ⟨C.zero,C.zeroSet,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.exclusion,C.exhaust,C.outside,?_⟩
  intro n m p q e H
  obtain ⟨pow,surj,coh⟩ := C.transition n m p q e H
  exact ⟨pow,global_forward C hp hs he n m p q e H,fun _ _ _ _ h => C.injective h,surj,coh⟩

theorem direct_global_injective (C : NewCore R F S z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) (he : NonemptyExt R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a) :
    Function.Injective F := by
  classical
  have hdis := tier_disjoint (power_of_direct C) hp hs he
  intro x y hxy
  by_cases hx : ∃ n p, R n w ∧ Edge R gp n p ∧ R x p
  · obtain ⟨n,p,hn,hp',hxp⟩ := hx
    obtain ⟨i,hi,hsi⟩ := C.omega.2 n hn
    have hiz : i ≠ z := fun h => C.zero ⟨n,h ▸ (hsi n).2 (Or.inr rfl)⟩
    obtain ⟨q,hq,_⟩ := C.pTotal i hi
    obtain ⟨e,hed,_⟩ := C.eTotal i ⟨hi,hiz⟩
    obtain ⟨_,range,inj,_,_⟩ := C.transition n i p q e ⟨hn,hi,hsi,hp',hq,hed⟩
    have hfx := range x hxp
    by_cases hy : ∃ m r, R m w ∧ Edge R gp m r ∧ R y r
    · obtain ⟨m,r,hm,hr,hyr⟩ := hy
      obtain ⟨j,hj,hsj⟩ := C.omega.2 m hm
      have hjz : j ≠ z := fun h => C.zero ⟨m,h ▸ (hsj m).2 (Or.inr rfl)⟩
      obtain ⟨t,ht,_⟩ := C.pTotal j hj
      obtain ⟨d,hd,_⟩ := C.eTotal j ⟨hj,hjz⟩
      have hfy := (C.transition m j r t d ⟨hm,hj,hsj,hr,ht,hd⟩).2.1 y hyr
      have hij := hdis i j q t (F x) hi hj hq ht hfx (hxy.symm ▸ hfy)
      subst j
      have hnm := InternalSimple.successor_inj hp hf hsi hsj
      subst m
      obtain ⟨p',_,huniq⟩ := C.pTotal n hn
      have hrp := (huniq r hr).trans (huniq p hp').symm
      exact inj x y hxp (hrp ▸ hyr) hxy
    · have hy' := C.outside y hy
      exact False.elim (hy ⟨i,q,hi,hq,(hxy.trans hy') ▸ hfx⟩)
  · have hx' := C.outside x hx
    by_cases hy : ∃ m r, R m w ∧ Edge R gp m r ∧ R y r
    · obtain ⟨m,r,hm,hr,hyr⟩ := hy
      obtain ⟨j,hj,hsj⟩ := C.omega.2 m hm
      have hjz : j ≠ z := fun h => C.zero ⟨m,h ▸ (hsj m).2 (Or.inr rfl)⟩
      obtain ⟨t,ht,_⟩ := C.pTotal j hj
      obtain ⟨d,hd,_⟩ := C.eTotal j ⟨hj,hjz⟩
      have hfy := (C.transition m j r t d ⟨hm,hj,hsj,hr,ht,hd⟩).2.1 y hyr
      exact False.elim (hx ⟨j,t,hj,ht,(hxy.symm.trans hx') ▸ hfy⟩)
    · exact hx'.symm.trans (hxy.trans (C.outside y hy))

theorem direct_to_global (C : NewCore R F S z w gp ge) (hp : HasPairs R)
    (hs : PureSeparation R) (he : NonemptyExt R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a) :
    GlobalCore R F S z w gp ge := by
  refine ⟨C.zero,C.zeroSet,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.exclusion,C.exhaust,C.outside,direct_global_injective C hp hs he hf,?_⟩
  intro n m p q e H
  obtain ⟨pow,_,_,surj,coh⟩ := C.transition n m p q e H
  exact ⟨pow,surj,coh⟩


/-- One unguarded global injectivity sentence (unused witness variables
0 through 3); the tier transition contains only surjectivity and coherence. -/
def globalInjectFO : A 4 :=
  .all (.all ((eq (f (v 4)) (f (v 5))).imp (eq (v 4) (v 5))))

def globalFO : A 4 :=
  (InternalSimple.guard.imp (InternalSimple.powerClause ⊓
    (InternalSimple.surjClause ⊓ coherenceClause))).all.all.all.all.all

def globalBody : B 4 :=
  embed.onBoundedFormula InternalReduced.zeroFO ⊓ (isSet 0 ⊓
  (embed.onBoundedFormula InternalReduced.omegaFO ⊓ (embed.onBoundedFormula InternalReduced.leastFO ⊓
  (embed.onBoundedFormula InternalReduced.pDomainFO ⊓ (embed.onBoundedFormula InternalReduced.eDomainFO ⊓
  (embed.onBoundedFormula InternalReduced.pTotalFO ⊓ (embed.onBoundedFormula InternalReduced.eTotalFO ⊓
  (embed.onBoundedFormula InternalReduced.emptyFO ⊓ (embed.onBoundedFormula InternalReduced.distinctFO ⊓
  (embed.onBoundedFormula InternalTCObstruction.tcFO ⊓ (exhaustSetFO ⊓
  (embed.onBoundedFormula InternalReduced.outsideFO ⊓ (embed.onBoundedFormula globalInjectFO ⊓ embed.onBoundedFormula globalFO)))))))))))))
def globalAx : B 0 := globalBody.ex.ex.ex.ex

local instance reduct [InternalSetSimplified.L.Structure M] : InternalReduced.L.Structure M := embed.reduct M

section Syntax
variable [InternalSetSimplified.L.Structure M]

@[simp] theorem eval_global_inject (z w gp ge : M) :
    sat globalInjectFO ![z,w,gp,ge] ↔ Function.Injective (Fof M) := by
  simp [globalInjectFO,Function.Injective,Fof,Fin.snoc]

@[simp] theorem eval_global (z w gp ge : M) :
    sat globalFO ![z,w,gp,ge] ↔ GlobalTransition (Rof M) (Fof M) w gp ge := by
  simp [globalFO,InternalSimple.guard,InternalSimple.powerClause,InternalSimple.surjClause,
    coherenceClause,GlobalTransition,Rof,Fof,InternalReduced.Sub,Fin.snoc] <;> rfl

theorem eval_global_body (z w gp ge : M) :
    sats globalBody ![z,w,gp,ge] ↔ GlobalCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  simp only [globalBody,sats_inf,sats_lift,sats_isSet,Matrix.cons_val_zero,
    InternalReduced.eval_zero,InternalReduced.eval_omega,InternalReduced.eval_least,
    InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,InternalReduced.eval_pTotal,
    InternalReduced.eval_eTotal,InternalReduced.eval_empty,InternalReduced.eval_distinct,
    InternalTCObstruction.eval_tc,eval_exhaustSet,InternalReduced.eval_outside,eval_global_inject,eval_global,
    Rof,Fof]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  · intro h
    exact ⟨h.zero,h.zeroSet,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,
      h.distinct,h.exclusion,h.exhaust,h.outside,h.injective,h.transition⟩

theorem eval_global_hierarchy : M ⊨ globalAx ↔
    ∃ z w gp ge : M, GlobalCore (Rof M) (Fof M) (Sof M) z w gp ge := by
  rw [sentence_sats]
  simp only [globalAx,sats_ex]
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply exists_congr; intro gp
  apply exists_congr; intro ge
  have h : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) z) w) gp) ge =
      ![z,w,gp,ge] := by funext i; fin_cases i <;> rfl
  rw [h,eval_global_body]

end Syntax

inductive Axiom : B 0 → Prop where
  | ambient {φ} : FiniteAmbient φ → Axiom (embed.onBoundedFormula (ExactFO.pure φ))
  | ext : Axiom setExtFO
  | nonempty : Axiom nonemptySetFO
  | separation (n : ℕ) (φ : PureS (n+1)) : Axiom (sepFO φ)
  | replacement (n : ℕ) (φ : PureS (n+2)) : Axiom (repFO φ)
  | hierarchy : Axiom globalAx

def Theory : InternalSetSimplified.L.Theory := {σ | Axiom σ}

section Syntax
variable [InternalSetSimplified.L.Structure M]

theorem global_pure_sep (h : M ⊨ InternalSetGlobal.Theory) : PureSeparation (Rof M) := by
  have hs := eval_sep_schema.1 (fun n φ => h.realize_of_mem _ (.separation n φ))
  intro n ψ a p
  obtain ⟨b,_,hb⟩ := hs n (PureS.ofOld ψ) a p
  exact ⟨b,fun x => by simpa only [PureS.eval_ofOld] using hb x⟩

theorem global_to_previous (h : M ⊨ InternalSetGlobal.Theory) :
    M ⊨ InternalSetSimplified.Theory := by
  have hp := eval_pairingSentence.1 ((eval_ambient _).1 (h.realize_of_mem _ (.ambient .pair)))
  have he := nonempty_ext_of_set (eval_nonemptySet.1 (h.realize_of_mem _ .nonempty))
    (eval_setExt.1 (h.realize_of_mem _ .ext))
  constructor
  intro σ hσ
  cases hσ with
  | ambient hφ => exact h.realize_of_mem _ (.ambient hφ)
  | ext => exact h.realize_of_mem _ .ext
  | nonempty => exact h.realize_of_mem _ .nonempty
  | separation n φ => exact h.realize_of_mem _ (.separation n φ)
  | replacement n φ => exact h.realize_of_mem _ (.replacement n φ)
  | hierarchy =>
    obtain ⟨z,w,gp,ge,C⟩ := eval_global_hierarchy.1 (h.realize_of_mem _ .hierarchy)
    exact eval_new_hierarchy.2 ⟨z,w,gp,ge,global_to_direct C hp (global_pure_sep h) he⟩

theorem previous_to_global (h : M ⊨ InternalSetSimplified.Theory) :
    M ⊨ InternalSetGlobal.Theory := by
  have ha := new_ambient h
  have hp := eval_pairingSentence.1 (ha _ .pair)
  have hf := eval_foundationSentence.1 (ha _ .foundation)
  have he := nonempty_ext_of_set (eval_nonemptySet.1 (h.realize_of_mem _ .nonempty))
    (eval_setExt.1 (h.realize_of_mem _ .ext))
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
    exact eval_global_hierarchy.2 ⟨z,w,gp,ge,direct_to_global C hp (ambient_sep ha) he hf⟩

theorem models_iff : (M ⊨ InternalSetGlobal.Theory) ↔ (M ⊨ InternalSetSimplified.Theory) :=
  ⟨global_to_previous,previous_to_global⟩

theorem compact_models_iff : (M ⊨ InternalSetGlobal.Theory) ↔ (M ⊨ InternalSetCompact.Theory) :=
  models_iff.trans InternalSetCompact.models_iff.symm

/-- Disjointness for every hierarchy witness in every model of the new exact
first-order theory. -/
theorem model_tier_disjoint (h : M ⊨ InternalSetGlobal.Theory)
    {z w gp ge : M} (C : GlobalCore (Rof M) (Fof M) (Sof M) z w gp ge) :
    DisjointTiers (Rof M) w gp := by
  have hp := eval_pairingSentence.1 ((eval_ambient _).1 (h.realize_of_mem _ (.ambient .pair)))
  have he := nonempty_ext_of_set (eval_nonemptySet.1 (h.realize_of_mem _ .nonempty))
    (eval_setExt.1 (h.realize_of_mem _ .ext))
  exact tier_disjoint (power_of_global C) hp (global_pure_sep h) he

theorem global_classification (h : M ⊨ InternalSetGlobal.Theory)
    {z w gp ge : M} (C : GlobalCore (Rof M) (Fof M) (Sof M) z w gp ge) :
    (∀ x, (Sof M x ∧ ¬ ∃ v, Rof M v x) ↔ x = z) ∧
    (∀ n p, Rof M n w ∧ Edge (Rof M) gp n p → ¬ Rof M z p) ∧
    (∀ x, ¬ Sof M x ↔ ∃ n, (Rof M n w ∧ n ≠ z) ∧ Edge (Rof M) ge n x) := by
  have hp := eval_pairingSentence.1 ((eval_ambient _).1 (h.realize_of_mem _ (.ambient .pair)))
  have he := nonempty_ext_of_set (eval_nonemptySet.1 (h.realize_of_mem _ .nonempty))
    (eval_setExt.1 (h.realize_of_mem _ .ext))
  exact new_classification (global_to_previous h) (global_to_direct C hp (global_pure_sep h) he)

end Syntax

theorem satisfiable_iff : InternalSetGlobal.Theory.IsSatisfiable ↔ InternalSetSimplified.Theory.IsSatisfiable := by
  constructor
  · rintro ⟨N⟩
    letI : N ⊨ InternalSetSimplified.Theory := global_to_previous (inferInstance : N ⊨ InternalSetGlobal.Theory)
    exact FirstOrder.Language.Theory.Model.isSatisfiable N
  · rintro ⟨N⟩
    letI : N ⊨ InternalSetGlobal.Theory := previous_to_global (inferInstance : N ⊨ InternalSetSimplified.Theory)
    exact FirstOrder.Language.Theory.Model.isSatisfiable N

theorem compact_satisfiable_iff : InternalSetGlobal.Theory.IsSatisfiable ↔ InternalSetCompact.Theory.IsSatisfiable :=
  satisfiable_iff.trans InternalSetCompact.satisfiable_iff.symm

theorem tc_satisfiable_iff : InternalSetGlobal.Theory.IsSatisfiable ↔ InternalTCConsistency.Theory.IsSatisfiable :=
  satisfiable_iff.trans InternalSetSimplified.satisfiable_iff

theorem boffa_to_global (h : Marked.Rank.BoffaZF.IsSatisfiable) : InternalSetGlobal.Theory.IsSatisfiable :=
  satisfiable_iff.2 (InternalSetSimplified.boffa_to_simplified h)

end StrictHomogeneity.RealEmpty.InternalSetGlobal
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.base_disjoint
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.tier_disjoint
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.global_forward
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.direct_global_injective
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.eval_global_hierarchy
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.models_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.compact_models_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.model_tier_disjoint
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.global_classification
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.compact_satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.tc_satisfiable_iff
#print axioms StrictHomogeneity.RealEmpty.InternalSetGlobal.boffa_to_global
