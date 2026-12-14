module

public import P.M96269
public import P.M60539

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open v747052 v747052.Sub

theorem w616425 (A : M.tov747052.Sub ι) : M.rel A A = 0 := M.w644840 le_rfl
theorem w899563 (A B : M.tov747052.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.v117787, w814341] using M.rel_map 1 A B
theorem w190774 (A B : M.tov747052.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, w899563]
theorem v518576 {A B B' : M.tov747052.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.w961613, h, M.w961613]
theorem w473026 {A A' : M.tov747052.Sub ι} (h : A ≤ A') (B : M.tov747052.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.w644840 h] using M.w668624 A A' B
theorem w895721 (A : M.tov747052.Sub ι) {B B' : M.tov747052.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.w644840 h] using M.w668624 A B B'
theorem v817723 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.v663963 t) := by rw [← M.rel_map, w899563]
theorem w399684 (t : Matrix κ ι R) (A B : M.tov747052.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ v663963 t ⊥) := by rw [v817723, v466605]
theorem w729207 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ v663963 t ⊥) := by
  rw [w399684, ← M.w961613, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem w865360 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ v663963 t ⊥) B := by
  rw [M.w729207 t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ v663963 t ⊥) (sup_le h inf_le_left),
    w190774]
theorem w697291 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι} (h : (A ⊔ B) ⊓ v663963 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← w899563, ← Sub.v732127, M.w729207 t le_sup_right, h, sup_bot_eq, w899563]
theorem w101176 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.tov747052.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.w697291 t (by rw [v751309 h, inf_bot_eq])
theorem w004905 (A B : M.tov747052.Sub ι) (A' B' : M.tov747052.Sub κ) :
    M.rel (A.w530411 A') (B.w530411 B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.tov747052.Sub ι) (X' : M.tov747052.Sub κ), (X.w530411 X').map (w051120 R Sum.inl) = X := fun X X' =>
    w998530 fun y => by
      simp only [v501117, w509559, w120907]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.tov747052.Sub ι) (X' : M.tov747052.Sub κ), (X.w530411 X').map (w051120 R Sum.inr) = X' := fun X X' =>
    w998530 fun y => by
      simp only [v501117, w509559, w120907]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.w530411 A') ((A ⊓ B).w530411 A') = M.rel A B := by
    rw [← hl A A', v817723, hl]
    refine M.v518576 (w998530 fun x => ?_)
    simp only [v695908, w509559, v205885, w120907]
    tauto
  have h₂ : M.rel ((A ⊓ B).w530411 A') ((A ⊓ B).w530411 (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', v817723, hr]
    refine M.v518576 (w998530 fun x => ?_)
    simp only [v695908, w509559, v205885, w120907]
    tauto
  rw [← M.w961613, w353628, M.rel_add (w175913 le_rfl inf_le_left) (w175913 inf_le_left le_rfl), h₁, h₂]
end w924590

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w847496 (A : M.Sub ι) : 0 ≤ w553964 A := ENNReal.toReal_nonneg
theorem w168669 {A B : M.Sub ι} (h : A ≤ B) : w553964 A ≤ w553964 B := w367611.monotone h
theorem w481802 {A B : M.Sub ι} (h : A ≤ B) (h' : w553964 B ≤ w553964 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (w367611 hlt).not_ge h'
theorem w462199 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = w553964 A - w553964 B := by
  rw [w553964, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (w306537 _ _) (w306537 _ _), w553964,
    add_sub_cancel_right]
theorem w217093 {A B : M.Sub ι} (h : B ≤ A) : w919496.v560712 A B = w553964 A - w553964 B := by
  rw [w919496.v560712, sup_eq_left.2 h, inf_eq_right.2 h, w230914, w230914]
theorem w751202 (t : Matrix κ ι R) (A B : M.Sub ι) :
    w919496.v560712 (A.map t : M.Sub κ) (B.map t) + w919496.v560712 (A ⊓ v747052.Sub.v663963 t ⊥) (B ⊓ v747052.Sub.v663963 t ⊥) ≤
      w919496.v560712 A B := by
  simp only [w919496.v560712, w230914]
  have h₁ := w361357 t (A ⊔ B)
  have h₂ := w361357 t (A ⊓ B)
  have h₃ := w168669 (M := M) (v747052.Sub.v101918 t A B)
  have h₄ : w553964 (A ⊓ v747052.Sub.v663963 t ⊥ ⊔ B ⊓ v747052.Sub.v663963 t ⊥) ≤ w553964 ((A ⊔ B) ⊓ v747052.Sub.v663963 t ⊥) :=
    w168669 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [v747052.Sub.v732127] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end w322504

end w357961
