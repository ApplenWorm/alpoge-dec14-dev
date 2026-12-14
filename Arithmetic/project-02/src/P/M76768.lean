import P.M21367
import P.M69347
import P.M31345

open scoped BigOperators
noncomputable section
namespace w439130.Flat.One
open w357961 NumberField Module w439130.w906888 w439130.w000119 w439130.w000119.v692232

namespace w476934

theorem w800450 (r : ℕ) : Fintype.card (v943885 r) = 3 * (r ^ 2 + 1) := by
  simp [v943885, Fintype.card_prod, Fintype.card_option]

theorem w406081 (r : ℕ) : Fintype.card (w667447 r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [w667447, v943885, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem w216023 (t : ℕ) : w484530 (t + 1) = 18 * (t + 2) := by
  unfold w484530 w265872
  ring

theorem w432125 (t : ℕ) :
    order t ≤ w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) := by
  have hs : 0 < w697493 3 := by norm_num [w697493, w606390, w030278, w521774]
  have h : 1 ≤ v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) := by
    unfold v258190 v896959.w355979
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order w839360
  exact Nat.le_mul_of_pos_right _ h

theorem w093130 (t : ℕ) : v655071 t ≤ v838020 t := by
  have h1 := w432125 t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ w484530 t := by simp only [w484530, w265872]; omega
  have hq : 1 ≤ w484530 t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) := le_trans h0 h1
  have w456038 := Nat.mul_le_mul_left (w484530 t ^ 2) he
  have w475049 := Nat.mul_le_mul_right (w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t))) hq
  unfold v655071 v838020
  apply max_le <;> nlinarith

theorem w831523 (t : ℕ) : Fintype.card (w667447 (w484530 (t + 1))) ≤ v655071 (t + 1) := by
  rw [w406081, w216023]
  unfold v655071
  refine le_trans ?_ (le_max_left _ _)
  rw [w216023]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem w620492 (t : ℕ) : Fintype.card (v943885 (w484530 (t + 1))) ≤ v655071 (t + 1) := by
  rw [w800450, w216023]
  unfold v655071
  refine le_trans ?_ (le_max_left _ _)
  rw [w216023]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem w088670 (t : ℕ) :
    Fintype.card (v943885 (w484530 (t + 1))) * (Fintype.card Unit + 1) ≤ v655071 (t + 1) := by
  rw [w800450, Fintype.card_unit, w216023]
  unfold v655071
  refine le_trans ?_ (le_max_left _ _)
  rw [w216023]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem w281758 (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (v455516 (t + 1) : ℝ) * w399445 (order (t + 1)) F =
      (w070576 t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F) := by
  simp only [w399445, w070576]
  push_cast
  ring

theorem w983477 (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end w476934

open w476934 in
theorem w403513 : w476934 := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have w842274 : Real.log |(discr F : ℝ)| / finrank ℚ F = w836812 F := rfl
  rw [w842274] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := w836812 F
  set D : ℝ := (w070576 t : ℝ)
  set K : ℝ := (C t (v838020 (t + 1)) : ℝ)
  have hN := w293640 x
  have hL : 0 ≤ L := w904142 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have w966046 : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * w351061.w647290 x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans w966046 hX)
  have w239852 : w351061.w647290 x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * w351061.ht x := by
    push_cast
    exact w983477 _ _ _ hu (by nlinarith)
  have hsize : (v455516 (t + 1) : ℝ) * w399445 (order (t + 1)) F ≤ w351061.ht x := by
    rw [w281758]
    nlinarith
  obtain ⟨c, w703197, w706694, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize w239852
  have hθ := hC t F (w667447 (w484530 (t + 1))) (v943885 (w484530 (t + 1))) (v943885 (w484530 (t + 1))) Unit (v838020 (t + 1)) c
    Sum.inl (w831523 t) (w620492 t) (w088670 t) (w093130 (t + 1)) w706694 hgen
  nlinarith

end w439130.Flat.One
