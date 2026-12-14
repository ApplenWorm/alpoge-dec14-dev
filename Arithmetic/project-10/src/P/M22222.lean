module
public import P.M55102

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w049477 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    x ^ δ ≤ (δ / (2 * π)) ^ δ * exp (2 * π * x) := by
  have hc : 0 < δ / (2 * π) := by positivity
  have h1 : x ≤ δ / (2 * π) * exp (2 * π * x / δ) := by
    have e : δ / (2 * π) * (2 * π * x / δ) = x := by field_simp
    calc x = δ / (2 * π) * (2 * π * x / δ) := e.symm
      _ ≤ δ / (2 * π) * exp (2 * π * x / δ) := by
          gcongr
          linarith [add_one_le_exp (2 * π * x / δ)]
  calc x ^ δ ≤ (δ / (2 * π) * exp (2 * π * x / δ)) ^ δ := rpow_le_rpow hx h1 hδ.le
    _ = (δ / (2 * π)) ^ δ * exp (2 * π * x / δ) ^ δ := mul_rpow hc.le (exp_pos _).le
    _ = (δ / (2 * π)) ^ δ * exp (2 * π * x) := by
        rw [← exp_mul]
        congr 2
        field_simp

private lemma w128861 {δ C₀ Y : ℝ} {k : ℕ} {a : ℤ} (hδ : 0 < δ) (hY : 0 < Y)
    (hR : |(a : ℝ)| ≤ k.divisors.card * √k)
    (hD : 1 ≤ k → (k.divisors.card : ℝ) ≤ C₀ * (k : ℝ) ^ (δ / 2)) :
    (1 : ℝ) ^ 2 * ‖(a : ℂ)‖ ^ 2 * exp (-4 * π * k * Y / 1) / (4 * π * k) ≤
      C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) * exp (-2 * π * Y) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [one_pow, Complex.norm_intCast, sq_abs, one_mul, neg_mul, CharP.cast_eq_zero,
      mul_zero, zero_mul, div_one, exp_zero, mul_one, div_zero, pow_zero]
    positivity
  have hD := hD hk
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w579870 : (0 : ℝ) ≤ k.divisors.card := by positivity
  have hnorm : ‖(a : ℂ)‖ = |(a : ℝ)| := by simp
  have ha : ‖(a : ℂ)‖ ^ 2 ≤ C₀ ^ 2 * (k : ℝ) ^ δ * k := by
    rw [hnorm]
    have h2 : |(a : ℝ)| ^ 2 ≤ ((k.divisors.card : ℝ) * √k) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hR 2
    have h3 : (k.divisors.card : ℝ) ^ 2 ≤ (C₀ * (k : ℝ) ^ (δ / 2)) ^ 2 :=
      pow_le_pow_left₀ w579870 hD 2
    have h4 : ((k : ℝ) ^ (δ / 2)) ^ 2 = (k : ℝ) ^ δ := by
      rw [← rpow_natCast, ← rpow_mul w532320.le]
      norm_num
    calc |(a : ℝ)| ^ 2 ≤ ((k.divisors.card : ℝ) * √k) ^ 2 := h2
      _ = (k.divisors.card : ℝ) ^ 2 * k := by rw [mul_pow, sq_sqrt w532320.le]
      _ ≤ (C₀ * (k : ℝ) ^ (δ / 2)) ^ 2 * k := by gcongr
      _ = C₀ ^ 2 * (k : ℝ) ^ δ * k := by rw [mul_pow, h4]
  have hY' : Y ^ δ * Y ^ (-δ) = 1 := by
    rw [rpow_neg hY.le, mul_inv_cancel₀ (rpow_pos_of_pos hY δ).ne']
  have w462571 : (k : ℝ) ^ δ ≤ (δ / (2 * π)) ^ δ * exp (2 * π * (k * Y)) * Y ^ (-δ) := by
    have := w049477 hδ (by positivity : (0 : ℝ) ≤ k * Y)
    rw [mul_rpow w532320.le hY.le] at this
    calc (k : ℝ) ^ δ = (k : ℝ) ^ δ * Y ^ δ * Y ^ (-δ) := by rw [mul_assoc, hY', mul_one]
      _ ≤ (δ / (2 * π)) ^ δ * exp (2 * π * (k * Y)) * Y ^ (-δ) := by gcongr
  have w354342 : exp (2 * π * (k * Y)) * exp (-4 * π * k * Y) = exp (-2 * π * Y) ^ k := by
    rw [← exp_add, ← exp_nat_mul]
    congr 1
    ring
  have hE : 0 ≤ exp (-4 * π * k * Y) := (exp_pos _).le
  calc (1 : ℝ) ^ 2 * ‖(a : ℂ)‖ ^ 2 * exp (-4 * π * k * Y / 1) / (4 * π * k)
      = ‖(a : ℂ)‖ ^ 2 / k * exp (-4 * π * k * Y) / (4 * π) := by
        rw [div_one, one_pow, one_mul]
        field_simp
    _ ≤ C₀ ^ 2 * (k : ℝ) ^ δ * exp (-4 * π * k * Y) / (4 * π) := by
        gcongr
        rw [div_le_iff₀ w532320]
        exact ha
    _ ≤ C₀ ^ 2 * ((δ / (2 * π)) ^ δ * exp (2 * π * (k * Y)) * Y ^ (-δ)) * exp (-4 * π * k * Y) /
          (4 * π) := by gcongr
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) *
          (exp (2 * π * (k * Y)) * exp (-4 * π * k * Y)) := by ring
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) * exp (-2 * π * Y) ^ k := by rw [w354342]

private lemma w430351 {δ C₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ / (2 * π) ≤ C₀ ^ 2 := by
  have hpi := pi_gt_three
  have hq : (δ / (2 * π)) ^ δ ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hδ.le
  calc C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ / (2 * π) ≤ C₀ ^ 2 / (4 * π) * 1 / (2 * π) := by
        gcongr
    _ = C₀ ^ 2 / (8 * π ^ 2) := by field_simp; ring
    _ ≤ C₀ ^ 2 := div_le_self (sq_nonneg _) (by nlinarith)

theorem w560638 : w817182 := by
  intro C hP hD n M f a hM hf hR Y hY
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set δ : ℝ := 1 / ((n : ℝ) + 1) with w930953
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  set C₀ : ℝ := (C (2 * n + 1) : ℝ) with w042394
  have hC₀ : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C₀ * (k : ℝ) ^ (δ / 2) := by
    intro k hk
    have h := hD (2 * n + 1) k hk
    have he : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
      rw [w930953]
      push_cast
      field_simp
      ring
    rwa [he] at h
  have hS : ((w584629 C n : ℕ) : ℝ) = C₀ ^ 2 := by
    simp [w584629, w042394]
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
    · exact AddSubgroup.mem_zmultiples 1
    · rw [Gamma0_mem]
      simp [ModularGroup.T]
  have w055743 : ((a 0 : ℤ) : ℂ) = 0 := by
    rw [← hf 0]
    exact CuspFormClass.qExpansion_coeff_zero f one_pos hΓ
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun k : ℕ => ((a k : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ k)
      (f τ) := by
    intro τ
    convert ModularForm.hasSum_qExpansion f one_pos hΓ τ using 3 with k
    exact (hf k).symm
  obtain ⟨w749115, -⟩ := hP f 1 Y (fun k => (a k : ℂ)) one_pos hY w055743 hsum
  rw [w749115]
  set r := exp (-2 * π * Y) with hr
  set K := C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) with hK
  set t : ℕ → ℝ := fun k =>
    (1 : ℝ) ^ 2 * ‖((a k : ℤ) : ℂ)‖ ^ 2 * exp (-4 * π * k * Y / 1) / (4 * π * k) with ht
  have w846707 : ∀ k, 0 ≤ t k := fun k => by positivity
  have w669565 : ∀ k, t k ≤ K * r ^ k := fun k =>
    w128861 hδ hY (hR k) (hC₀ k)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos])
  have hK0 : 0 ≤ K := by positivity
  have hg : Summable fun k : ℕ => K * r ^ k := (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have w082701 : Summable t := Summable.of_nonneg_of_le w846707 w669565 hg
  rw [← ENNReal.ofReal_tsum_of_nonneg w846707 w082701]
  apply ENNReal.ofReal_le_ofReal
  have w404111 : t 0 = 0 := by simp [ht]
  have hshift : ∑' k, t k ≤ K * r / (1 - r) := by
    rw [w082701.tsum_eq_zero_add, w404111, zero_add]
    calc ∑' k, t (k + 1) ≤ ∑' k : ℕ, K * r * r ^ k :=
          (w082701.comp_injective (add_left_injective 1)).tsum_le_tsum
            (fun k => by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using w669565 (k + 1))
            ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
      _ = K * r / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have w354342 : 1 + 2 * π * Y ≤ exp (2 * π * Y) := by linarith [add_one_le_exp (2 * π * Y)]
  have w805134 : r * exp (2 * π * Y) = 1 := by rw [hr, ← exp_add]; simp
  have w702938 : r / (1 - r) ≤ 1 / (2 * π * Y) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have w439650 : Y ^ (-1 - δ) = Y ^ (-δ) / Y := by
    rw [sub_eq_add_neg, rpow_add hY, rpow_neg_one]
    ring
  have w597482 : 0 ≤ Y ^ (-1 - δ) := (rpow_pos_of_pos hY _).le
  calc ∑' k, t k ≤ K * r / (1 - r) := hshift
    _ = K * (r / (1 - r)) := by ring
    _ ≤ K * (1 / (2 * π * Y)) := by gcongr
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ / (2 * π) * Y ^ (-1 - δ) := by
        rw [w439650, hK]
        field_simp
    _ ≤ C₀ ^ 2 * Y ^ (-1 - δ) := mul_le_mul_of_nonneg_right (w430351 hδ hδ1) w597482
    _ = ((w584629 C n : ℕ) : ℝ) * Y ^ (-1 - δ) := by rw [hS]

end w387988
