module

public import P.M21712
public import P.M09732
import P.M08215

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
open v747052.Sub v556251 w790957
universe u

structure w530795 (M : w322504.{0} ℚ) (T : v556251) where
  w199037 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.v229830 (w199037 S) ∧ T.v857391 (w199037 S) = w322504.w553964 S
  w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S.w530411 S' : M.Sub (ι ⊕ κ)) = (w199037 S).w530411 (w199037 S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S ⊓ S'.v663963 (w837720 ℚ t)) = w199037 S ⊓ (w199037 S').v663963 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (w199037 S).map t ≤ w199037 (S.map (w837720 ℚ t))

theorem w195259 (M : w322504.{0} ℚ) (hm : M.v296260 = 1) (T : v556251) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.v229830 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.v857391 (T.v609327 (v747052.Sub.v814383 v fun i => V (a i))) = w322504.w553964 (w104239 v fun i => U (a i))) :
    ∃ b : w530795 M T, ∀ a, b.w199037 (U a) = V a := by
  obtain ⟨f, atom, w410029, w326219, map_f⟩ := w608276 gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (w326219 ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (w837720 ℚ t))).1 := fun t S => by
    rw [map_f]
    exact w217889 (T.w944867 t _ (f _ S).2.1) (w112036 t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.v663963 (w837720 ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.v663963 t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.v561332 (hS.w088030 t hB) (le_inf (mono ι inf_le_left)
      (w122697.1 ((map_le t _).trans (mono κ (w122697.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := w789067 (hS.w088030 t hB) t
    have h₂ := w789067 hS t
    have h₃ := w322504.w361357 (w837720 ℚ t) (S ⊓ B.v663963 (w837720 ℚ t))
    have h₄ := w322504.w361357 (w837720 ℚ t) S
    have h₅ : T.v857391 (T.v609327 ((f ι S).1.map t)) = w322504.w553964 (S.map (w837720 ℚ t) : M.Sub κ) := by
      rw [← w410029, map_f]; rfl
    have h₆ : T.v857391 (T.v609327 ((f ι S).1.map t) ⊓ (f κ B).1) = w322504.w553964 (S.map (w837720 ℚ t) ⊓ B : M.Sub κ) := by
      rw [← w410029, w326219, map_f]; rfl
    rw [w394889, inf_assoc, ← v747052.Sub.v584414, inf_bot_eq] at h₁ h₃
    rw [w759215 (T.w944867 t _ hS.1) (w112036 t hS.2.1) hB.1 hB.2.1, w722763 hB] at h₁
    rw [w410029] at h₂ ⊢
    linarith
  have w207560 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.v561332 w891229.1 (f ι ⊤).2.2.1 (by rw [w891229.2, w410029, w322504.w038050, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, w410029 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.w530411 B)).1 = (f ι S).1.w530411 (f κ B).1
  rw [w747032, ← top_inf_eq (S.v663963 _), ← w361061 (R := ℚ), ← w361061 (R := ℚ), comap_f, comap_f, w207560,
    inf_assoc, ← w747032, w016701, inf_eq_right.2 (w175913 (f ι S).2.2.1 (f κ B).2.2.1)]

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w557385 (hm : M.v296260 = 1) : b.w199037 (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.v561332 w891229.1 (b.pure ⊤).1.2.1 (by rw [w891229.2, (b.pure ⊤).2, w322504.w038050, hm, mul_one])
theorem w422231 : b.w199037 (⊥ : M.Sub ι) = ⊥ :=
  (w762388.1.v561332 (b.pure ⊥).1 bot_le (by rw [w762388.2, (b.pure ⊥).2, w322504.w629957])).symm
theorem w569206 (S S' : M.Sub ι) : b.w199037 (S ⊓ S') = b.w199037 S ⊓ b.w199037 S' := by
  classical
  simpa only [w672750, w814341] using b.comap 1 S S'
private theorem w536965 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.w199037 (S.map (w837720 ℚ t)) = T.v609327 ((b.w199037 S).map t) := by
  have hS := (b.pure S).1
  refine ((w253585 (T.w944867 t _ hS.1) (w112036 t hS.2.1)).1.v561332 (b.pure _).1
    (w309285 (T.w944867 t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := w789067 hS t
  rw [← b.w422231, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [w322504.w361357 (w837720 ℚ t) S]
theorem w368118 (S S' : M.Sub ι) : b.w199037 (S ⊔ S') = T.v609327 (b.w199037 S ⊔ b.w199037 S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((w253585 mem (sup_le hS.2.1 hS'.2.1)).1.v561332 (b.pure _).1
    (w309285 mem (b.pure _).1 (b.w199037.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := w679105 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [w722763 hS, w722763 hS', w722763 (hS.v467638 hS'), ← b.w569206, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [w322504.w863387 S S']
theorem w980270 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.w199037 S) (T.w247121 φ (b.w199037 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.w980270 (b.pure S').1 hφ).trans_eq ?_
  rw [← b.w569206, (b.pure _).2, (b.pure _).2, ← w322504.w462199 inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (w322504.w306537 _ _), M.w961613]

section w696799
variable {Γ : Type} [Group Γ] (a : v747052.w696799 Γ M.tov747052) (a' : T.w696799 Γ) (g : Γ)

private theorem w847684 (hm : M.v296260 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.w199037 U) = b.w199037 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) :
    a'.app g (b.w199037 S) = b.w199037 ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [v747052.Hom.w696044, b.w422231, a'.v906890]
  | inf _ _ e e' => rw [v747052.Hom.w102243, b.w569206, b.w569206, a'.v467638 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [v747052.Hom.w107827, b.w368118, b.w368118,
      a'.v609327 g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := w782199 t
    rw [w583701 hc, v747052.Hom.w169061, b.w536965, b.w536965,
      a'.v609327 g (T.w944867 t _ hA.1) (w112036 t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := w782199 t
    rw [w956577 hc, v747052.Hom.w884161, ← top_inf_eq (B.v663963 _),
      ← top_inf_eq (((a.hom g).app _ B).v663963 _), b.comap, b.comap, b.w557385 hm,
      a'.w088030 g t _ w909028 _ (b.pure B).1.1, a'.o, e]
end w696799

theorem w774904 (hm : M.v296260 = 1) {Γ : Type} [Group Γ] (a : v747052.w696799 Γ M.tov747052)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((a.hom g).app ι S) = w322504.w553964 S) (a' : T.w696799 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.w056596 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.w199037 U) = b.w199037 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.w199037 S) = b.w199037 ((a.hom g).app ι S) := by
  let f : M.Sub ι → w459909 T ι := fun S => ⟨a'.app g (b.w199037 S), (a'.v451400 g (b.pure S).1).1⟩
  let f' : M.Sub ι → w459909 T ι := fun S => ⟨b.w199037 ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.v171196 g (b.pure A).1.1 (b.pure B).1.1).2 (b.w199037.mono le)
  have hf' : Monotone f' := fun A B le => b.w199037.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (w919496.w456796 (s := {B | v747052.v968609 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (w919496.w446086 hf fun A => (a'.v451400 g (b.pure A).1).2.trans (b.pure A).2)
    (w919496.w446086 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.w847684 a a' g hm (h g) hB)) S)
end w530795

end w357961
