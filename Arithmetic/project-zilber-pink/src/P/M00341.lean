module
public import P.M25131
public import P.M58216
public import P.M06548
public import P.M48242
public import P.M42902
public import P.M64625

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

end v166225

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w611632 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w389864 w809109 := by
  classical
  obtain ⟨c1, hc1, w424931⟩ := w432674.w451848 h
  obtain ⟨c2, w009678, htop⟩ := w492705.w035504 h
  refine ⟨c2 + 8 * c1, fun w809109 w916902 => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have w110546 : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have w181890 : E.w492462 = k * R := by
    simp [w904492.v999155.w492462, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.w492462 : ℝ) + 1) * Real.log (4 * d * ((E.w492462 : ℝ) + 1)) with hm
  have hD := w405826.w623499 h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.w492462), -h.w445346 ((E.v892529 ((Q : L), 1)).step ((E.w492462 : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (-(h.w445346 (E.w915440 (j + 1)) - h.w445346 (E.w915440 j)) +
        Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 + m) :=
    Finset.sum_le_sum fun j hj => by
      have := w424931 E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have w427663 : ∑ j ∈ Finset.range (2 * E.w492462), (h.w445346 (E.w915440 (j + 1)) - h.w445346 (E.w915440 j)) =
      h.w445346 (E.w915440 (2 * E.w492462)) - h.w445346 (E.w915440 0) := Finset.sum_range_sub (fun j => h.w445346 (E.w915440 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.w492462), (-(h.w445346 (E.w915440 (j + 1)) - h.w445346 (E.w915440 j)) +
        Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 + m) =
      -(h.w445346 (E.w915440 (2 * E.w492462)) - h.w445346 (E.w915440 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174 +
        ((2 * E.w492462 : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, w427663, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, w904102.w998333 h E] at hsum
  have hΓ := htop E
  have w375690 := w904102.w383669 h E
  have hoff := w904102.w903612 h E hg hQ
  have w427098 := w904102.w013512 h E (p := ((Q : L), 1)) hoff.1
  rw [E.tov999155.w775319 hoff] at w427098
  have w925635 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [w904102.w254167 h E hg]
  simp only [w925635] at w427098
  have w670647 := mul_le_mul_of_nonneg_left (w375690.trans w427098) hL
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w820559 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have w406342 : (E.w492462 : ℝ) = k * R := by exact_mod_cast w181890
  have w091241 : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨w113289, w671926, hB0, w809222, w043364, w942730⟩ := w904102.w644382 w110546 w578897 w820559
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have w437587 : 0 ≤ Λ := Real.log_nonneg w113289
  have w826553 : Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) ≤ Λ := by
    rw [w091241, w406342]; exact Real.log_le_log (by positivity) w671926
  have w837082 : Real.log (4 * d * ((E.w492462 : ℝ) + 1)) ≤ 2 * Λ := by
    rw [w406342, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.w492462 : ℕ) : ℝ) = 2 * (E.w492462 : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.w492462 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [w406342]; ring
  have w966046 : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right w809222 (by positivity)
  have hA : c2 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left w826553 (mul_nonneg w009678 w966046)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX w009678) w437587
  have w823810 : 0 ≤ Real.log (4 * d * ((E.w492462 : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
    nlinarith)
  have hB1 := w904102.w747688 hc1 (by positivity) w406342 (by rw [w406342]; exact w043364) w823810 w837082
  have w861530 : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [w861530] at hB1
  have hB : 2 * (E.w492462 : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) w437587
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ w809109 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w916902 (by positivity)) w437587
  have hC' : w809109 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = w809109 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.v319926 (E.v892529 ((Q : L), 1)) ≤ ∑ v, h.v319926 (E.z v) +
      Real.log Q * (∑ v, w530770 (E.z v) (E.v565840.v892529 (-((v : ℕ) : L), 1)) - w225675 (E.v892529 ((Q : L), 1)) ^ 2) +
      w809109 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end v166225

end w883580.Field
