module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace w920300.Base.w414292

theorem v175911 {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem w538386 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem w205747 {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact v175911 (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem w367823 {a₁ A w328809 : ℝ} {K c₀ c : ℕ} (w186227 : 0 < w328809) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈w328809⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + w328809 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈w328809⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have w350689 : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have w808654 : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have w379786 : w328809 ≤ (⌈w328809⌉₊ : ℝ) := Nat.le_ceil _
  have w614570 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have w190203 : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have w094685 : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right w350689 w614570
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem w606485 {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have w328808 : 1 ≤ Real.log x := by
    have w306891 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨w328808, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) w328808; linarith⟩

theorem w107878 {ϑ M x : ℝ} {n : ℕ} (w370961 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (w694113 : M ≤ x ^ ϑ) (w033666 : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have w143865 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have w452441 : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨w143865, w694113.trans hn1, hnx, w452441, w033666.trans w452441, Real.log_le_log w143865 hnx⟩

theorem w238004 {w328809 : ℝ} {n : ℕ} (w186227 : 0 < w328809) (w143865 : (0 : ℝ) < n) (hL : Real.log 10 / w328809 ≤ Real.log n) :
    ((n : ℝ) ^ (-w328809))⁻¹ = (n : ℝ) ^ w328809 ∧ 0 < (n : ℝ) ^ (-w328809) ∧
      Real.log ((n : ℝ) ^ (-w328809))⁻¹ = w328809 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-w328809))⁻¹ ∧ (n : ℝ) ^ (-w328809) ≤ 1 / 10 := by
  have w727141 : ((n : ℝ) ^ (-w328809))⁻¹ = (n : ℝ) ^ w328809 := by rw [Real.rpow_neg w143865.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-w328809) := Real.rpow_pos_of_pos w143865 _
  have w195725 : Real.log ((n : ℝ) ^ (-w328809))⁻¹ = w328809 * Real.log n := by rw [w727141, Real.log_rpow w143865]
  have w243605 : 10 ≤ ((n : ℝ) ^ (-w328809))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-w328809))⁻¹ := by
      rw [w195725]; rw [div_le_iff₀ w186227] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨w727141, hε0, w195725, w243605, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem w368282 {ε w328809 x : ℝ} {n : ℕ} (w143865 : (0 : ℝ) < n) (hε0 : 0 < ε) (w243605 : 10 ≤ ε⁻¹)
    (w195725 : Real.log ε⁻¹ = w328809 * Real.log n) (w452441 : 1 ≤ Real.log n) (hx : 16 ≤ x) (w470214 : ε⁻¹ ≤ x ^ w328809) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * w328809 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * w328809 + 1) := by
  have hx0 : 0 < x := by linarith
  have w222397 : 0 < ε⁻¹ := inv_pos.2 hε0
  have w215941 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have w944147 : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have w169478 : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have w690720 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨w169478, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) w143865) (mul_le_mul_of_nonneg_right w690720 w143865.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos w222397 2)).ne' w143865.ne', Real.log_mul (by norm_num) (pow_pos w222397 2).ne',
      Real.log_pow, w195725] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * w328809) = (x ^ w328809) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * w328809) := by rw [e];   exact pow_le_pow_left₀ w222397.le w470214 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * w328809) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem w545843 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end w920300.Base.w414292
