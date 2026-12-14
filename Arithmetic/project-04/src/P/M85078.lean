module
public import P.M44073

@[expose] public section

namespace w387988

private lemma w817835 {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * (6 / (1 - 5 * (δ / (36 + 5 * δ)))) = 6 + δ := by
  have h : (36 + 5 * δ) ≠ 0 := by positivity
  have h1 : 1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

theorem w120200 : w615142 := by
  intro w552858 δ hδ
  have w859713 : 0 < 36 + 5 * δ := by positivity
  obtain ⟨K, hK⟩ := w552858 (δ / (36 + 5 * δ)) (div_pos hδ w859713)
    (by rw [div_lt_iff₀ w859713]; linarith)
  set ε : ℝ := δ / (36 + 5 * δ)
  set p : ℝ := 6 / (1 - 5 * ε)
  have w354342 : (1 + ε) * p = 6 + δ := w817835 hδ
  refine ⟨6 ^ 12 * (|K| * 36 ^ (1 + ε)) ^ p, fun W hΔ hW => ?_⟩
  have hN : (0 : ℝ) ≤ w445573 W := Nat.cast_nonneg _
  have w005182 : (0 : ℝ) ≤ 36 * (w445573 W : ℝ) := by positivity
  have habs : |K * (36 * (w445573 W : ℝ)) ^ (1 + ε)| =
      |K| * (36 * (w445573 W : ℝ)) ^ (1 + ε) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg w005182 _)]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K * (36 * (w445573 W : ℝ)) ^ (1 + ε)) ^ p := hK W hΔ hW
    _ ≤ 6 ^ 12 * (|K| * (36 * (w445573 W : ℝ)) ^ (1 + ε)) ^ p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← habs]
        exact (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)
    _ = 6 ^ 12 * (|K| * 36 ^ (1 + ε)) ^ p * (w445573 W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow (by norm_num) hN, ← mul_assoc,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hN _), ← Real.rpow_mul hN, w354342,
          mul_assoc]

end w387988
