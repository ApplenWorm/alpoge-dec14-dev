module

public import P.M68111

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w773256
open v746865

structure v011500 (A : v746865) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.v968609 S
attribute [instance] v011500.fin

variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : v746865) : Setoid (v011500 A) where
  r x y := ∃ e : x.ι ≃ y.ι, v639631 e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, w096767 _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, w513568, e.self_trans_symm, w096767]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← w513568, h, h']⟩ }

def v463352 (A : v746865) : Type 1 := Quotient (inferInstance : Setoid (v011500 A))

def v500975 (S : A.M.Sub ι) (h : A.v968609 S) : v463352 A := Quotient.mk _ ⟨ι, S, h⟩

theorem w001036 {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : v500975 S h = v500975 S' h' ↔ ∃ e : ι ≃ κ, v639631 e S = S' :=
  Quotient.eq

theorem w787047 (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.v968609 S) (h') : v500975 (v639631 e S) h' = v500975 S h :=
  (w001036.2 ⟨e, rfl⟩).symm

theorem w987675 {S S' : A.M.Sub ι} (e : S = S') (h h') : v500975 S h = v500975 S' h' := by subst e; rfl

@[elab_as_elim]
theorem v463352.v777704 {P : v463352 A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.v968609 S), P (v500975 S h))
    (a : v463352 A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem w390486 ⦃x x' : v011500 A⦄ (h : x ≈ x') ⦃y y' : v011500 A⦄ (h' : y ≈ y') :
    (⟨_, w550236 x.S y.S, w999643 x.word y.word⟩ : v011500 A) ≈ ⟨_, w550236 x'.S y'.S, w999643 x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [w835936, h, h']⟩

instance : Add (v463352 A) := ⟨Quotient.map₂ (fun x y => ⟨_, w550236 x.S y.S, w999643 x.word y.word⟩) w390486⟩
instance : Zero (v463352 A) := ⟨v500975 (⊥ : A.M.Sub Empty) w870049⟩

theorem w580082 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.v968609 S) (h' : A.v968609 S') (h'') :
    v500975 (w550236 S S') h'' = v500975 S h + v500975 S' h' := rfl

theorem v463352.v918466 (a b : v463352 A) : a + b = b + a := by
  induction a using v463352.v777704
  induction b using v463352.v777704
  exact w001036.2 ⟨_, w190188 _ _⟩

theorem v463352.v329268 (a b c : v463352 A) : a + b + c = a + (b + c) := by
  induction a using v463352.v777704
  induction b using v463352.v777704
  induction c using v463352.v777704
  exact w001036.2 ⟨_, w465866 _ _ _⟩

theorem w121520 [IsEmpty ι] {S : A.M.Sub ι} (h : A.v968609 S) (a : v463352 A) : v500975 S h + a = a := by
  induction a using v463352.v777704
  exact w001036.2 ⟨_, w908293 _ _⟩

instance : AddCommMonoid (v463352 A) where
  add_assoc := v463352.v329268
  add_comm := v463352.v918466
  zero_add := w121520 _
  add_zero a := (v463352.v918466 a 0).trans (w121520 _ a)
  nsmul := nsmulRec

theorem w484337 [IsEmpty ι] {S : A.M.Sub ι} (h : A.v968609 S) : v500975 S h = 0 :=
  (add_zero _).symm.trans (w121520 h 0)

theorem w443266 (g : w354531 v642603) ⦃x y : v011500 A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, w450670 g x.word⟩ : v011500 A) ≈ ⟨_, (A.act.hom g).app _ y.S, w450670 g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).w169061 _ _).symm.trans (congrArg _ h)⟩

instance : SMul (w354531 v642603) (v463352 A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, w450670 g x.word⟩) (w443266 g)⟩

theorem w731743 (g : w354531 v642603) {S : A.M.Sub ι} (h : A.v968609 S) :
    g • v500975 S h = v500975 ((A.act.hom g).app ι S) (w450670 g h) := rfl

instance : MulAction (w354531 v642603) (v463352 A) where
  one_smul a := by
    induction a using v463352.v777704
    exact w987675 (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using v463352.v777704
    exact w987675 (A.act.mul g h _ _) _ _

theorem v463352.v503104 (g : w354531 v642603) (a b : v463352 A) : g • (a + b) = g • a + g • b := by
  induction a using v463352.v777704
  induction b using v463352.v777704
  exact w987675 (w726016 _ _ _) _ _

end w357961.w773256
