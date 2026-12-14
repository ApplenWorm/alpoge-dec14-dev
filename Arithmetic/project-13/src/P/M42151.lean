import P.M57941
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

namespace w439130.w906888
open NumberField Module

theorem w989390 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have w823810 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have w740289 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 w579870
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith

end w439130.w906888

namespace w439130.w906888
open NumberField MvPolynomial IsDedekindDomain

theorem w293640 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.w647290 x := by
  unfold w351061.w647290
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma w992236 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]

private lemma w820677 {F : Type} [Field F] [NumberField F] (r : 𝓞 F)
    (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem w571976 {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    w426654 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ w351061.w647290 ((a : F) / b) := by
  unfold w426654 w351061.w647290
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have w646408 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v w573381
    simp only [Set.mem_ofPred_eq] at w573381 ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := w992236 v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at w573381
    exact lt_irrefl _ w573381
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v w573381
    simp only [Set.mem_ofPred_eq] at w573381 ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := w992236 v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at w573381
    simp at w573381
  have hS := w820677 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (w646408.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using w646408)
    fun _ _ _ => Real.log_natCast_nonneg _

end w439130.w906888

namespace w439130.w906888
open MvPolynomial

private theorem w419365 (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have w713276 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, w713276]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)

private theorem w098639 {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))

theorem w316315 (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have w254759 : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (w098639 ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (w098639 ![0, 1] (by simp) (by simp))
  have w477685 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (w098639 ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left w477685,
    squarefree_mul_iff.mpr ⟨w254759, h0.squarefree, h1.squarefree⟩,
    (w419365 K).squarefree⟩

end w439130.w906888
