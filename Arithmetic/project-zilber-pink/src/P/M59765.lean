module
public import P.M33961
public import P.M70407

@[expose] public section

noncomputable section
namespace w357961.w080701
open w903466 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w359919 : (w543479 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem w601980 (a : K) : (w543479 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem w004024 : w543479 (K := K) OnePoint.infty = w345583 w059592 w427728 1 := by
  apply Subtype.ext
  rw [w359919]
  change _ = (w059592 (1 : K)).1 * (w427728 (-1⁻¹ : K)).1 * (w059592 (1 : K)).1
  simp [w059592, w427728]

theorem w186847 (g : SpecialLinearGroup (Fin 2) K) : ((w543479 (v455516 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show v455516 (g 0 0) (g 1 0) = OnePoint.infty by simp [v455516, h]]
    simp [w359919, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show v455516 (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [v455516, h]]
    simp [w601980, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem w463395 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, v455516 (g 0 0) (g 1 0) = s ∧ v455516 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [v455516], by simp [v455516]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨w059592 a, by simp [v455516, w059592], by simp [v455516, w059592]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [v455516]
      · simp [v455516, hab]
        field_simp

theorem w355980 (u : M.tov747052.w775052ˣ) : w610807 u (0 : M.F) = 0 := w322504.w608777 _ _

theorem w901143 {u : M.tov747052.w775052ˣ} {T : M.Sub Unit} (h : Stab u.1 T) : w610807 u (w560912.v777704 T) = w560912.v777704 T :=
  w551076 fun a => by
    rw [w560912.w340612]
    split_ifs
    exacts [le_top, h, (v747052.Sub.w257148 _).le]

theorem w647146 (u : M.tov747052.w775052ˣ) {x x' : M.F} (h : w560912.w880964 x x') : w560912.w880964 (w610807 u x) (w610807 u x') := by
  unfold w560912.w880964 at h ⊢
  rw [← w836857, h, w355980]

theorem w690641 {u : M.tov747052.w775052ˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : w560912.w911999 x x' T) : w560912.w911999 (w610807 u x) (w610807 u x') T := by
  unfold w560912.w911999 at h ⊢
  rw [← w901143 hT, w767119, w767119]
  exact h
end w357961.w080701
