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
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem w190774 (A B : M.tov747052.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, w899563]

theorem v518576 {A B B' : M.tov747052.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.w961613 A B, h, M.w961613]

theorem w473026 {A A' : M.tov747052.Sub ι} (h : A ≤ A') (B : M.tov747052.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← w899563 M A, ← w899563 M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem w895721 (A : M.tov747052.Sub ι) {B B' : M.tov747052.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.w961613 A B, ← M.w961613 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem v817723 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.v663963 t) := by
  rw [← M.rel_map, w899563]

theorem w399684 (t : Matrix κ ι R) (A B : M.tov747052.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ v663963 t ⊥) := by
  rw [v817723, v466605]

theorem w729207 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ v663963 t ⊥) := by
  rw [w399684]
  apply v518576
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem w865360 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ v663963 t ⊥) B := by
  rw [w729207 M t h, M.rel_add le_sup_left (sup_le h inf_le_left), w190774]

theorem w697291 (t : Matrix κ ι R) {A B : M.tov747052.Sub ι}
    (h : (A ⊔ B) ⊓ v663963 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [w399684]
  apply v518576
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem w101176 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.tov747052.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [w399684, v751309 h, sup_bot_eq]

private theorem w285048 (X : M.tov747052.Sub ι) (Y Z : M.tov747052.Sub κ) :
    M.rel (X.w530411 Y) ((⊤ : M.tov747052.Sub ι).w530411 Z) = M.rel Y Z := by
  rw [w747032 ⊤ Z, v726718, top_inf_eq, ← v817723]
  congr
  ext y
  simp only [w708436, w509559]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem w090275 (X W : M.tov747052.Sub ι) (Y : M.tov747052.Sub κ) :
    M.rel (X.w530411 Y) (W.w530411 (⊤ : M.tov747052.Sub κ)) = M.rel X W := by
  rw [w747032 W ⊤, v726718, inf_top_eq, ← v817723]
  congr
  ext y
  simp only [w708436, w509559]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem w004905 (A B : M.tov747052.Sub ι) (A' B' : M.tov747052.Sub κ) :
    M.rel (A.w530411 A') (B.w530411 B') = M.rel A B + M.rel A' B' := by
  rw [← M.w961613 (A.w530411 A'), w353628,
    M.rel_add (w175913 le_rfl inf_le_left) (w175913 inf_le_left le_rfl),
    ← w090275 M A B A', ← w285048 M (A ⊓ B) A' B',
    ← M.w961613 _ (B.w530411 ⊤), ← M.w961613 _ ((⊤ : M.tov747052.Sub ι).w530411 B')]
  simp only [w353628, inf_top_eq]
end w924590

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w847496 (A : M.Sub ι) : 0 ≤ w553964 A := ENNReal.toReal_nonneg

theorem w168669 {A B : M.Sub ι} (h : A ≤ B) : w553964 A ≤ w553964 B := w367611.monotone h

theorem w481802 {A B : M.Sub ι} (h : A ≤ B) (h' : w553964 B ≤ w553964 A) : A = B :=
  h.eq_of_not_lt fun hl => (w367611 hl).not_ge h'

theorem w462199 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = w553964 A - w553964 B := by
  unfold w553964
  rw [M.rel_add bot_le h, ENNReal.toReal_add (w306537 A B) (w306537 B ⊥),
    add_sub_cancel_right]

theorem w217093 {A B : M.Sub ι} (h : B ≤ A) : w919496.v560712 A B = w553964 A - w553964 B := by
  simp [w919496.v560712, h, w230914]

theorem w751202 (t : Matrix κ ι R) (A B : M.Sub ι) :
    w919496.v560712 (A.map t : M.Sub κ) (B.map t) +
      w919496.v560712 (A ⊓ v747052.Sub.v663963 t ⊥) (B ⊓ v747052.Sub.v663963 t ⊥) ≤ w919496.v560712 A B := by
  simp only [w919496.v560712, w230914, ← v747052.Sub.v732127, inf_inf_inf_comm, inf_idem]
  linarith [w361357 t (A ⊔ B), w361357 t (A ⊓ B), w168669 (v747052.Sub.v101918 t A B),
    w168669 (M := M) (sup_le (inf_le_inf_right (v747052.Sub.v663963 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end w322504

end w357961
