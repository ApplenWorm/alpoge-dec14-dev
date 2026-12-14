module
public import P.M44073

public section

namespace w387988

open Real

private lemma w268921 {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h1 : 1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
    field_simp
    ring
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [h1, h2]
  field_simp
  ring

private lemma w411410 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have w285842 : 0 ≤ N ^ b := rpow_nonneg hN b
  have w515705 : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow w515705.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK w285842, ← rpow_mul hN]

theorem w864930 : w635033 := by
  intro w552858 δ hδ
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have w316566 : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨K, hK⟩ := w552858 _ hε0 w316566
  refine ⟨K ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹, fun x y hxy w418967 => ?_⟩
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := w411410 hM (Nat.cast_nonneg _) ha (hK x y hxy w418967)
  rwa [w268921 hδ] at h

end w387988
