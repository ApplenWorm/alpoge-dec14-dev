module
public import P.M22359

@[expose] public section

namespace w387988

open w351061 Real

private lemma w994180 {ε K K' : ℝ} (h : w481361 ε K) (hK : K ≤ K') : w481361 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma w482959 {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma w268921 {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [w482959 hδ, h2]
  field_simp
  ring

private lemma w201694 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [w482959 hδ, h2]
  linarith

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

private lemma w185513 (m : ℕ) :
    (1 : ℝ) / ((w865801 m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [w865801]
  push_cast
  field_simp
  ring

theorem w043320 : w101925 := by
  intro hInt w552858 K hK m x y hxy w418967
  have hε := w185513 m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (w865801 m)) 1 : ℕ) : ℝ) with w831577
  have w833145 : 1 ≤ K' := by
    rw [w831577]
    exact_mod_cast le_max_right _ _
  have w083233 : w481361 (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact w994180 (hK _) (by rw [w831577]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have w316566 : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have w126156 := w552858 _ _ hε0 w316566 w833145 (hInt _ _ w083233) x y hxy w418967
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := w411410 hM (Nat.cast_nonneg _) ha w126156
  rw [w268921 hδ] at h
  refine h.trans ?_
  have w462571 : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le w833145 (by exact_mod_cast w201694 hδ hδ1)
  rw [rpow_natCast] at w462571
  rw [w802433, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right w462571 (rpow_nonneg (Nat.cast_nonneg _) _)

end w387988
