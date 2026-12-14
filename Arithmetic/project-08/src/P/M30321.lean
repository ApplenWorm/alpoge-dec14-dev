module

public import P.M53530
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Modular

@[expose] public section

namespace w387988

open UpperHalfPlane ModularForm Real
open scoped MatrixGroups

private lemma w591389 (z : ℍ) :
    ‖Complex.exp (2 * π * Complex.I * z)‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma w824479 (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    Real.exp (-(3 * Real.exp (-2 * π * z.im))) ≤ ‖∏' n, (1 - eta_q n (z : ℂ))‖ ∧
      ‖∏' n, (1 - eta_q n (z : ℂ))‖ ≤ Real.exp (3 * Real.exp (-2 * π * z.im)) := by
  set r := Real.exp (-2 * π * z.im) with w125413
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hnorm : ∀ n, ‖eta_q n (z : ℂ)‖ = r ^ (n + 1) := by
    intro n
    rw [eta_q_eq_pow, norm_pow, w591389]
  have w713276 : ∀ n, (1 - eta_q n (z : ℂ)) ≠ 0 := fun n => one_sub_eta_q_ne_zero n z.2
  have hsum : Summable fun n => ‖eta_q n (z : ℂ)‖ := by
    simpa using summable_eta_q z
  have w463900 : Summable fun n => Complex.log (1 - eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hsum.of_norm.neg
  have hbound : ∀ n, ‖Complex.log (1 - eta_q n (z : ℂ))‖ ≤ 3 / 2 * r ^ (n + 1) := by
    intro n
    have w740289 : ‖-eta_q n (z : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_neg, hnorm]
      exact (pow_le_of_le_one hr0 (by linarith) (by omega)).trans hr
    have h := Complex.norm_log_one_add_half_le_self w740289
    rw [norm_neg, hnorm] at h
    simpa [sub_eq_add_neg] using h
  have w702938 : HasSum (fun n : ℕ => 3 / 2 * r ^ (n + 1)) (3 / 2 * r * (1 - r)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (3 / 2 * r)
    convert this using 1
    funext n
    ring
  have w555781 : Summable fun n => ‖Complex.log (1 - eta_q n (z : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound w702938.summable
  have hL : ‖∑' n, Complex.log (1 - eta_q n (z : ℂ))‖ ≤ 3 * r := by
    calc ‖∑' n, Complex.log (1 - eta_q n (z : ℂ))‖
        ≤ ∑' n, ‖Complex.log (1 - eta_q n (z : ℂ))‖ := norm_tsum_le_tsum_norm w555781
      _ ≤ ∑' n : ℕ, 3 / 2 * r ^ (n + 1) := w555781.tsum_le_tsum hbound w702938.summable
      _ = 3 / 2 * r * (1 - r)⁻¹ := w702938.tsum_eq
      _ ≤ 3 * r := by
        have h1 : 0 < 1 - r := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ h1]
        nlinarith
  rw [← Complex.cexp_tsum_eq_tprod w713276 w463900, Complex.norm_exp]
  have w795422 := Complex.abs_re_le_norm (∑' n, Complex.log (1 - eta_q n (z : ℂ)))
  constructor
  · exact Real.exp_le_exp.mpr (by rw [abs_le] at w795422; linarith [w795422.1])
  · exact Real.exp_le_exp.mpr (by rw [abs_le] at w795422; linarith [w795422.2])

private lemma w019378 (z : ℍ) :
    ‖discriminant z‖ = Real.exp (-2 * π * z.im) * ‖∏' n, (1 - eta_q n (z : ℂ))‖ ^ 24 := by
  simp only [discriminant, eta, mul_pow, norm_mul, norm_pow, Function.Periodic.norm_qParam]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [UpperHalfPlane.coe_im]
  push_cast
  ring

private lemma w220696 (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    Real.exp (-2 * π * z.im) * Real.exp (-36) ≤ ‖discriminant z‖ ∧
      ‖discriminant z‖ ≤ Real.exp (-2 * π * z.im) * Real.exp 36 := by
  obtain ⟨h1, h2⟩ := w824479 z hr
  set r := Real.exp (-2 * π * z.im)
  set P := ‖∏' n, (1 - eta_q n (z : ℂ))‖
  have hr0 : 0 < r := Real.exp_pos _
  rw [w019378]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hr0.le
    calc Real.exp (-36) ≤ Real.exp (-(3 * r)) ^ 24 := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
      _ ≤ P ^ 24 := pow_le_pow_left₀ (Real.exp_pos _).le h1 24
  · apply mul_le_mul_of_nonneg_left _ hr0.le
    calc P ^ 24 ≤ Real.exp (3 * r) ^ 24 := pow_le_pow_left₀ (norm_nonneg _) h2 24
      _ ≤ Real.exp 36 := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith

private lemma w857571 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 4 / 5 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

private lemma w955687 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    Real.exp (-2 * π * τ.im) ≤ 1 / 2 := by
  have hy := w857571 hτ
  have hπ := Real.pi_gt_three
  have h1 : 1 + 1 ≤ Real.exp (2 * π * τ.im) :=
    (Real.add_one_le_exp _).trans' (by nlinarith)
  rw [show -2 * π * τ.im = -(2 * π * τ.im) by ring, Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma w491783 : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma w217594 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) w491783 n

private lemma w120717 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    ‖discriminant τ‖ * τ.im ^ 6 ≤ Real.exp 50 := by
  have hy := w857571 hτ
  have hπ := Real.pi_gt_three
  obtain ⟨-, h2⟩ := w220696 τ (w955687 hτ)
  have hfac : τ.im ^ 6 / (Nat.factorial 6) ≤ Real.exp τ.im :=
    Real.pow_div_factorial_le_exp τ.im (by linarith) 6
  have w080488 : τ.im ^ 6 ≤ 720 * Real.exp (2 * π * τ.im) := by
    have w911673 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [w911673, div_le_iff₀ (by norm_num)] at hfac
    have : Real.exp τ.im ≤ Real.exp (2 * π * τ.im) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hr : Real.exp (-2 * π * τ.im) * τ.im ^ 6 ≤ 720 := by
    have hinv : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-2 * π * τ.im)]
  have w433471 : (720 : ℝ) ≤ Real.exp 14 := by
    have := w217594 14
    norm_num at this
    linarith
  calc ‖discriminant τ‖ * τ.im ^ 6
      ≤ Real.exp (-2 * π * τ.im) * Real.exp 36 * τ.im ^ 6 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (Real.exp (-2 * π * τ.im) * τ.im ^ 6) * Real.exp 36 := by ring
    _ ≤ Real.exp 14 * Real.exp 36 :=
        mul_le_mul_of_nonneg_right (hr.trans w433471) (Real.exp_pos _).le
    _ = Real.exp 50 := by rw [← Real.exp_add]; norm_num

private lemma w378395 (z : ℍ) : ‖discriminant z‖ * z.im ^ 6 ≤ Real.exp 50 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h1 := w120717 hg
  have : SlashInvariantFormClass (CuspForm 𝒮ℒ 12) (CongruenceSubgroup.Gamma 1) 12 :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  have hΔ : CuspForm.discriminant (g • z) = (denom g z) ^ (12 : ℤ) * CuspForm.discriminant z :=
    SlashInvariantForm.slash_action_eqn_SL'' CuspForm.discriminant
      (CongruenceSubgroup.mem_Gamma_one g) z
  simp only [CuspForm.coe_discriminant] at hΔ
  rw [hΔ, ModularGroup.im_smul_eq_div_normSq] at h1
  have hd : denom g z ≠ 0 := denom_ne_zero g z
  have hn : 0 < ‖denom g z‖ := norm_pos_iff.mpr hd
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_zpow] at h1
  convert h1 using 1
  field_simp

private lemma w151733 (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 1000) :
    ‖E₄ z - 1‖ ≤ 1 / 2 := by
  set r := Real.exp (-2 * π * z.im) with w125413
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) z
  simp_rw [zpow_natCast] at hE
  rw [tsum_pnat_eq_tsum_succ (f := fun n ↦
    (ArithmeticFunction.sigma (4 - 1) n : ℂ) * Complex.exp (2 * π * Complex.I * z) ^ n)] at hE
  have hB : (2 * ((4 : ℕ) : ℂ) / ((bernoulli 4 : ℚ) : ℂ)) = -240 := by
    rw [show bernoulli 4 = -1 / 30 by decide +kernel]
    push_cast
    norm_num
  set S := ∑' n : ℕ, (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
    Complex.exp (2 * π * Complex.I * z) ^ (n + 1) with hS
  have w745764 : E₄ z - 1 = 240 * S := by
    change ModularForm.E _ z - 1 = _
    rw [hE, hB]
    ring
  have w220495 : ∀ n : ℕ, ‖(ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * z) ^ (n + 1)‖ ≤ r * (16 * r) ^ n := by
    intro n
    rw [norm_mul, norm_pow, w591389, Complex.norm_natCast]
    have hσ : (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℝ) ≤ 16 ^ n := by
      have h1 := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
      have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h3 : (n + 1) ^ 4 ≤ 16 ^ n := by
        calc (n + 1) ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left h2 4
          _ = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast h1.trans h3
    calc (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℝ) * r ^ (n + 1)
        ≤ 16 ^ n * r ^ (n + 1) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = r * (16 * r) ^ n := by ring
  have w702938 : HasSum (fun n : ℕ => r * (16 * r) ^ n) (r * (1 - 16 * r)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left r
  have hsn : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * z) ^ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) w220495 w702938.summable
  have w886785 : ‖S‖ ≤ 2 * r := by
    calc ‖S‖ ≤ _ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, r * (16 * r) ^ n := hsn.tsum_le_tsum w220495 w702938.summable
      _ = r * (1 - 16 * r)⁻¹ := w702938.tsum_eq
      _ ≤ 2 * r := by
        have h1 : 0 < 1 - 16 * r := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ h1]
        nlinarith
  rw [w745764, norm_mul]
  norm_num
  linarith

private lemma w714341 (z : ℍ) (hz : 2 ≤ z.im) : 1 / 2 ≤ ‖E₄ z‖ := by
  have hπ := Real.pi_gt_three
  have hr : Real.exp (-2 * π * z.im) ≤ 1 / 1000 := by
    have h12 : Real.exp (-2 * π * z.im) ≤ Real.exp (-(12 : ℕ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have h := w217594 12
    rw [Real.exp_neg] at h12
    have : (1 : ℝ) / 1000 ≥ (Real.exp (12 : ℕ))⁻¹ := by
      rw [ge_iff_le, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h ⊢
      linarith
    linarith
  have h := w151733 z hr
  have := norm_sub_norm_le (1 : ℂ) (E₄ z)
  rw [norm_sub_rev] at h
  simp only [norm_one] at this
  linarith

private lemma w328308 {c₄ c₆ μ : ℂ} {τ : ℍ} (h : w556194 c₄ c₆ τ μ) :
    1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) = E₄ τ ^ 3 / discriminant τ := by
  obtain ⟨hμ, h4, w911673⟩ := h
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have w647932 := discriminant_ne_zero τ
  have hE : E₄ τ ^ 3 - E₆ τ ^ 2 = 1728 * discriminant τ := by
    rw [hΔ]; ring
  rw [h4, w911673, show (μ ^ 4 * E₄ τ) ^ 3 - (μ ^ 6 * E₆ τ) ^ 2 = μ ^ 12 * (E₄ τ ^ 3 - E₆ τ ^ 2) by ring,
    hE]
  field_simp

private lemma w283005 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    Real.exp (-60) ≤ ‖discriminant τ‖ * τ.im ^ 6 * max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := by
  have hy := w857571 hτ
  have hy2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have w647932 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr (discriminant_ne_zero τ)
  rcases lt_or_ge τ.im 2 with hlt | w112245
  · obtain ⟨h1, -⟩ := w220696 τ (w955687 hτ)
    have hπ := Real.pi_lt_d2
    have hr : Real.exp (-13) ≤ Real.exp (-2 * π * τ.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have w849434 : (1 : ℝ) / 4 ≤ τ.im ^ 6 := by
      have : τ.im ^ 6 = (τ.im ^ 2) ^ 3 := by ring
      rw [this]
      have w341115 : (3 : ℝ) / 4 ≤ τ.im ^ 2 := by linarith
      calc (1 : ℝ) / 4 ≤ (3 / 4) ^ 3 := by norm_num
        _ ≤ (τ.im ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) w341115 3
    have w441559 : Real.exp (-2) ≤ 1 / 4 := by
      have h := w217594 2
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h ⊢
      linarith
    have hD : Real.exp (-49) ≤ ‖discriminant τ‖ := by
      calc Real.exp (-49) = Real.exp (-13) * Real.exp (-36) := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (-2 * π * τ.im) * Real.exp (-36) :=
            mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
        _ ≤ _ := h1
    have hm : (1 : ℝ) ≤ max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := le_max_left _ _
    calc Real.exp (-60) ≤ Real.exp (-49) * Real.exp (-2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ ‖discriminant τ‖ * (1 / 4) :=
          mul_le_mul hD w441559 (Real.exp_pos _).le w647932.le
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 := mul_le_mul_of_nonneg_left w849434 w647932.le
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 * max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := by
          exact le_mul_of_one_le_right (by positivity) hm
  · have hE := w714341 τ w112245
    have hm : ‖E₄ τ ^ 3 / discriminant τ‖ ≤ max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := le_max_right _ _
    have hq : ‖discriminant τ‖ * ‖E₄ τ ^ 3 / discriminant τ‖ = ‖E₄ τ‖ ^ 3 := by
      rw [norm_div, norm_pow]; field_simp
    have w849434 : (64 : ℝ) ≤ τ.im ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ τ.im ^ 6 := pow_le_pow_left₀ (by norm_num) w112245 6
    have w303042 : (1 : ℝ) / 8 ≤ ‖E₄ τ‖ ^ 3 := by
      calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
        _ ≤ ‖E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
    have he : Real.exp (-60) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    calc Real.exp (-60) ≤ 64 * (1 / 8) := by linarith
      _ ≤ τ.im ^ 6 * ‖E₄ τ‖ ^ 3 := mul_le_mul w849434 w303042 (by norm_num) (by positivity)
      _ = τ.im ^ 6 * (‖discriminant τ‖ * ‖E₄ τ ^ 3 / discriminant τ‖) := by rw [hq]
      _ ≤ τ.im ^ 6 * (‖discriminant τ‖ * max 1 ‖E₄ τ ^ 3 / discriminant τ‖) := by gcongr
      _ = _ := by ring

private lemma w497390 (τ : ℍ) (p : ℝ) (hp : 0 < p) (D : ℂ) (hD0 : D ≠ 0)
    (hD : ‖D‖ * (τ.im / p) ^ 6 ≤ Real.exp 50) :
    ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * p ^ 6) ≤ ‖discriminant τ / D‖ := by
  have w547519 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hy := τ.im_pos
  rw [norm_div, div_le_div_iff₀ (by positivity) w547519]
  have hD' : ‖D‖ * τ.im ^ 6 ≤ Real.exp 50 * p ^ 6 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hD
    exact hD
  have hΔ := norm_nonneg (discriminant τ)
  calc ‖discriminant τ‖ * τ.im ^ 6 * ‖D‖ = ‖discriminant τ‖ * (‖D‖ * τ.im ^ 6) := by ring
    _ ≤ ‖discriminant τ‖ * (Real.exp 50 * p ^ 6) := mul_le_mul_of_nonneg_left hD' hΔ

theorem w414747 : w910097 := by
  intro p _ τ c₄ c₆ μ a hp hτ w245098 _ _
  rw [w328308 w245098]
  set M := max 1 ‖E₄ τ ^ 3 / discriminant τ‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w800715 := w283005 hτ
  have hy := τ.im_pos
  have hR : ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * (p : ℝ) ^ 6) ≤ ‖w285655 τ a‖ := by
    unfold w285655
    split_ifs with ha
    · apply w497390 τ p hp0
      · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp0.ne')) (discriminant_ne_zero _)
      · have h := w378395 (w663149 p • τ)
        have w588651 : (w663149 p • τ).im = p * τ.im := by rw [UpperHalfPlane.pos_real_im]; rfl
        rw [w588651] at h
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc (p : ℝ) ^ 12 * ‖discriminant (w663149 p • τ)‖ * (τ.im / p) ^ 6
            = ‖discriminant (w663149 p • τ)‖ * (p * τ.im) ^ 6 := by field_simp
          _ ≤ _ := h
    · apply w497390 τ p hp0 _ (discriminant_ne_zero _)
      have h := w378395
        (w570638 p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))
      have w588651 : (w570638 p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ)).im = τ.im / p := by
        rw [UpperHalfPlane.pos_real_im, UpperHalfPlane.vadd_im]
        simp only [w570638]
        ring
      rwa [w588651] at h
  have hpos : 0 < Real.exp (-110) / (M * (p : ℝ) ^ 6) := by positivity
  have hB : Real.exp (-110) / (M * (p : ℝ) ^ 6) ≤ ‖w285655 τ a‖ := by
    calc Real.exp (-110) / (M * (p : ℝ) ^ 6)
        = Real.exp (-60) / M / (Real.exp 50 * (p : ℝ) ^ 6) := by
          rw [show Real.exp (-110) = Real.exp (-60) / Real.exp 50 by
            rw [← Real.exp_sub]; norm_num]
          field_simp
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * (p : ℝ) ^ 6) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          exact w800715
      _ ≤ _ := hR
  have w463900 := Real.log_le_log hpos hB
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_exp] at w463900
  have w159769 : 0 ≤ Real.log p := Real.log_nonneg hp1
  push_cast at w463900
  linarith

end w387988
