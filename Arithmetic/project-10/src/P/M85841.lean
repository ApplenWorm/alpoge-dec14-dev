module
public import P.M62182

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

private lemma w510239 {δ C₀ Y : ℝ} {n : ℕ} {a : ℤ} (hδ : 0 < δ) (hY : 0 < Y)
    (hR : |(a : ℝ)| ≤ n.divisors.card * √n)
    (hD : (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (δ / 2)) :
    (1 : ℝ) ^ 2 * ‖(a : ℂ)‖ ^ 2 * exp (-4 * π * n * Y / 1) / (4 * π * n) ≤
      C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) * exp (-2 * π * Y) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    positivity
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  have w579870 : (0 : ℝ) ≤ n.divisors.card := by positivity
  have hnorm : ‖(a : ℂ)‖ = |(a : ℝ)| := by simp
  have ha : ‖(a : ℂ)‖ ^ 2 ≤ C₀ ^ 2 * (n : ℝ) ^ δ * n := by
    rw [hnorm]
    have h2 : |(a : ℝ)| ^ 2 ≤ ((n.divisors.card : ℝ) * √n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hR 2
    have h3 : (n.divisors.card : ℝ) ^ 2 ≤ (C₀ * (n : ℝ) ^ (δ / 2)) ^ 2 :=
      pow_le_pow_left₀ w579870 hD 2
    have h4 : ((n : ℝ) ^ (δ / 2)) ^ 2 = (n : ℝ) ^ δ := by
      rw [← rpow_natCast, ← rpow_mul w143865.le]
      norm_num
    calc |(a : ℝ)| ^ 2 ≤ ((n.divisors.card : ℝ) * √n) ^ 2 := h2
      _ = (n.divisors.card : ℝ) ^ 2 * n := by rw [mul_pow, sq_sqrt w143865.le]
      _ ≤ (C₀ * (n : ℝ) ^ (δ / 2)) ^ 2 * n := by gcongr
      _ = C₀ ^ 2 * (n : ℝ) ^ δ * n := by rw [mul_pow, h4]
  have hY' : Y ^ δ * Y ^ (-δ) = 1 := by
    rw [rpow_neg hY.le, mul_inv_cancel₀ (rpow_pos_of_pos hY δ).ne']
  have w462571 : (n : ℝ) ^ δ ≤ (δ / (2 * π)) ^ δ * exp (2 * π * (n * Y)) * Y ^ (-δ) := by
    have := w049477 hδ (by positivity : (0 : ℝ) ≤ n * Y)
    rw [mul_rpow w143865.le hY.le] at this
    calc (n : ℝ) ^ δ = (n : ℝ) ^ δ * Y ^ δ * Y ^ (-δ) := by rw [mul_assoc, hY', mul_one]
      _ ≤ (δ / (2 * π)) ^ δ * exp (2 * π * (n * Y)) * Y ^ (-δ) := by gcongr
  have w354342 : exp (2 * π * (n * Y)) * exp (-4 * π * n * Y) = exp (-2 * π * Y) ^ n := by
    rw [← exp_add, ← exp_nat_mul]
    congr 1
    ring
  have hE : 0 ≤ exp (-4 * π * n * Y) := (exp_pos _).le
  calc (1 : ℝ) ^ 2 * ‖(a : ℂ)‖ ^ 2 * exp (-4 * π * n * Y / 1) / (4 * π * n)
      = ‖(a : ℂ)‖ ^ 2 / n * exp (-4 * π * n * Y) / (4 * π) := by
        rw [div_one, one_pow, one_mul]
        field_simp
    _ ≤ C₀ ^ 2 * (n : ℝ) ^ δ * exp (-4 * π * n * Y) / (4 * π) := by
        gcongr
        rw [div_le_iff₀ w143865]
        exact ha
    _ ≤ C₀ ^ 2 * ((δ / (2 * π)) ^ δ * exp (2 * π * (n * Y)) * Y ^ (-δ)) * exp (-4 * π * n * Y) /
          (4 * π) := by gcongr
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) *
          (exp (2 * π * (n * Y)) * exp (-4 * π * n * Y)) := by ring
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) * exp (-2 * π * Y) ^ n := by rw [w354342]

theorem w650436 : w049898 := by
  intro hP hD δ hδ
  obtain ⟨C₀, hC₀⟩ := hD (δ / 2) (by positivity)
  refine ⟨C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ / (2 * π), ?_⟩
  intro M f a hM hf hR Y hY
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
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => ((a n : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (f τ) := by
    intro τ
    convert ModularForm.hasSum_qExpansion f one_pos hΓ τ using 3 with n
    exact (hf n).symm
  obtain ⟨w749115, -⟩ := hP f 1 Y (fun n => (a n : ℂ)) one_pos hY w055743 hsum
  rw [w749115]
  set r := exp (-2 * π * Y) with hr
  set K := C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ * Y ^ (-δ) with hK
  set t : ℕ → ℝ := fun n =>
    (1 : ℝ) ^ 2 * ‖((a n : ℤ) : ℂ)‖ ^ 2 * exp (-4 * π * n * Y / 1) / (4 * π * n) with ht
  have w846707 : ∀ n, 0 ≤ t n := fun n => by positivity
  have w669565 : ∀ n, t n ≤ K * r ^ n := fun n =>
    w510239 hδ hY (hR n) (hC₀ n)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos])
  have hK0 : 0 ≤ K := by positivity
  have hg : Summable fun n : ℕ => K * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have w082701 : Summable t := Summable.of_nonneg_of_le w846707 w669565 hg
  rw [← ENNReal.ofReal_tsum_of_nonneg w846707 w082701]
  apply ENNReal.ofReal_le_ofReal
  have w404111 : t 0 = 0 := by simp [ht]
  have hshift : ∑' n, t n ≤ K * r / (1 - r) := by
    rw [w082701.tsum_eq_zero_add, w404111, zero_add]
    calc ∑' n, t (n + 1) ≤ ∑' n : ℕ, K * r * r ^ n :=
          (w082701.comp_injective (add_left_injective 1)).tsum_le_tsum
            (fun n => by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using w669565 (n + 1))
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
  calc ∑' n, t n ≤ K * r / (1 - r) := hshift
    _ = K * (r / (1 - r)) := by ring
    _ ≤ K * (1 / (2 * π * Y)) := by gcongr
    _ = C₀ ^ 2 / (4 * π) * (δ / (2 * π)) ^ δ / (2 * π) * Y ^ (-1 - δ) := by
        rw [w439650, hK]
        field_simp

end w387988
