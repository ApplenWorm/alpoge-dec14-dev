module
public import P.M56327

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm

private lemma w663110 (M : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
  · exact AddSubgroup.mem_zmultiples 1
  · exact Gamma0_mem.mpr (by simp [ModularGroup.T])

private lemma w049477 {b x n : ℝ} (hb : 0 < b) (hx : 0 < x) (hn : 0 ≤ n) :
    n ^ b ≤ (b / x) ^ b * exp (n * x) := by
  have h1 : n * x / b ≤ exp (n * x / b) := by linarith [add_one_le_exp (n * x / b)]
  have h2 : (n * x / b) ^ b ≤ exp (n * x) := by
    calc (n * x / b) ^ b ≤ exp (n * x / b) ^ b :=
          rpow_le_rpow (by positivity) h1 hb.le
      _ = exp (n * x) := by rw [← exp_mul, div_mul_cancel₀ _ hb.ne']
  calc n ^ b = (b / x) ^ b * (n * x / b) ^ b := by
        rw [← mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
    _ ≤ (b / x) ^ b * exp (n * x) := by gcongr

private lemma w248401 {x : ℝ} (hx : 0 < x) : exp (-x) / (1 - exp (-x)) ≤ 1 / x := by
  have hr : exp (-x) < 1 := by simpa using exp_lt_exp.mpr (show -x < 0 by linarith)
  rw [div_le_div_iff₀ (by linarith) hx, one_mul]
  have h := add_one_le_exp x
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  nlinarith [exp_pos (-x)]

private lemma w896048 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : w669086 f a) {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ K * (n : ℝ) ^ b) (τ : ℍ) :
    ‖f τ‖ ≤ K * (b / π) ^ b / π * τ.im ^ (-(b + 1)) := by
  have hY := τ.im_pos
  set Y := τ.im with w850221
  have : Fact (IsCusp OnePoint.infty ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (w663110 M)⟩
  have hsum := ModularForm.hasSum_qExpansion (f := f) one_pos (w663110 M) τ
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simp only [hf'] at hsum
  have ha0 : (a 0 : ℝ) = 0 := by
    have := ha 0
    rw [Nat.cast_zero, zero_rpow hb.ne', mul_zero] at this
    exact abs_nonpos_iff.mp this
  have w703883 := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at w703883
  rw [show ((a 0 : ℤ) : ℂ) = 0 by exact_mod_cast ha0, sub_zero] at w703883
  set r := exp (-(π * Y)) with hr
  have hr1 : r < 1 := by
    rw [hr, ← exp_zero]; exact exp_lt_exp.mpr (by nlinarith [pi_pos])
  have hr0 : 0 ≤ r := (exp_pos _).le
  set D := K * (b / (π * Y)) ^ b with hD
  have w702938 : HasSum (fun n : ℕ => D * r ^ (n + 1)) (D * (r / (1 - r))) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (D * r)
    convert this using 1
    · ext n; ring
    · field_simp
  have hle := w703883.norm_le_of_bounded w702938 (fun n => by
    rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, Complex.norm_intCast]
    have hq : exp (-2 * π * (τ : ℂ).im / 1) ^ (n + 1) = r ^ (n + 1) * r ^ (n + 1) := by
      rw [← mul_pow, hr, ← exp_add]
      congr 2
      rw [w850221, UpperHalfPlane.coe_im, div_one]
      ring
    rw [hq]
    have hn := w049477 (n := ((n + 1 : ℕ) : ℝ)) hb (mul_pos pi_pos hY) (by positivity)
    have w354342 : exp (((n + 1 : ℕ) : ℝ) * (π * Y)) * r ^ (n + 1) = 1 := by
      rw [hr, ← exp_nat_mul, ← exp_add]; simp
    calc |(a (n + 1) : ℝ)| * (r ^ (n + 1) * r ^ (n + 1))
        ≤ K * ((n + 1 : ℕ) : ℝ) ^ b * (r ^ (n + 1) * r ^ (n + 1)) := by
          gcongr; exact ha (n + 1)
      _ ≤ K * ((b / (π * Y)) ^ b * exp (((n + 1 : ℕ) : ℝ) * (π * Y))) *
            (r ^ (n + 1) * r ^ (n + 1)) := by gcongr
      _ = D * r ^ (n + 1) := by
          rw [hD]; linear_combination K * (b / (π * Y)) ^ b * r ^ (n + 1) * w354342)
  have w762077 : r / (1 - r) ≤ 1 / (π * Y) := w248401 (mul_pos pi_pos hY)
  have hD0 : 0 ≤ D := by positivity
  calc ‖f τ‖ ≤ D * (r / (1 - r)) := hle
    _ ≤ D * (1 / (π * Y)) := by gcongr
    _ = K * (b / π) ^ b / π * Y ^ (-(b + 1)) := by
      rw [hD, ← div_div, div_rpow (by positivity) hY.le, rpow_neg hY.le, rpow_add hY, rpow_one]
      field_simp

private lemma w909406 {t : ℝ} (ht : 0 < t) : (ofComplex (Complex.I * t)).im = t := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  simp [UpperHalfPlane.im]

private lemma w128104 {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (hF : w917580 f) {A β : ℝ} (hA : ∀ τ : ℍ, ‖f τ‖ ≤ A * τ.im ^ (-β))
    {t : ℝ} (ht : 0 < t) :
    ‖f (ofComplex (Complex.I * t))‖ ≤ A * (M : ℝ) ^ (β - 1) * t ^ (β - 2) := by
  obtain ⟨w, hw⟩ := hF
  have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
  have w245137 : 0 < (M : ℝ) * t := mul_pos w931902 ht
  have w113293 : ((M : ℂ) * t) ≠ 0 := by exact_mod_cast w245137.ne'
  have w588651 : 0 < (Complex.I / ((M : ℂ) * t)).im := by
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simpa using div_pos one_pos w245137
  let τ : ℍ := ⟨Complex.I / ((M : ℂ) * t), w588651⟩
  have hτ' : (ofComplex (Complex.I * t) : ℂ) = Complex.I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  have hrel : (M : ℂ) * τ * ofComplex (Complex.I * t) = -1 := by
    rw [hτ']
    change (M : ℂ) * (Complex.I / ((M : ℂ) * t)) * (Complex.I * t) = -1
    rw [show (M : ℂ) * (Complex.I / ((M : ℂ) * t)) * (Complex.I * t) =
      Complex.I ^ 2 * (((M : ℂ) * t) / ((M : ℂ) * t)) by ring, div_self w113293, Complex.I_sq]
    ring
  have key := hw τ _ hrel
  have w827820 : τ.im = 1 / ((M : ℝ) * t) := by
    change (Complex.I / ((M : ℂ) * t)).im = _
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simp
  have w855900 : ‖(τ : ℂ)‖ = 1 / ((M : ℝ) * t) := by
    change ‖Complex.I / ((M : ℂ) * t)‖ = _
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, norm_div,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg w245137.le]
  have hw1 : ‖((w : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or w with h | h <;> simp [h]
  rw [key, norm_mul, norm_mul, norm_mul, norm_pow, hw1, w855900, Complex.norm_natCast]
  calc 1 * (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * ‖f τ‖
      ≤ 1 * (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * (A * τ.im ^ (-β)) := by gcongr; exact hA τ
    _ = A * (M : ℝ) ^ (β - 1) * t ^ (β - 2) := by
      rw [w827820, one_div, inv_rpow w245137.le, rpow_neg w245137.le, inv_inv, mul_rpow w931902.le ht.le,
        rpow_sub w931902, rpow_sub ht, rpow_one, rpow_two]
      field_simp

private lemma w545459 {g : ℝ → ℂ} {A β m : ℝ} {s : ℂ} (hm : 1 ≤ m) (hA : 0 ≤ A)
    (hβ : 3 / 2 ≤ β) (hσ1 : 3 / 4 ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (h1 : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ A * t ^ (-β))
    (h2 : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ A * m ^ (β - 1) * t ^ (β - 2)) :
    ‖mellin g s‖ ≤ 8 * A * m ^ ((β - s.re) / 2) := by
  set σ := s.re with hσ
  have hm0 : 0 < m := by linarith
  set T := m ^ (-(1 / 2) : ℝ) with w954161
  have hT : 0 < T := rpow_pos_of_pos hm0 _
  set u : ℝ → ℝ := fun t => A * m ^ (β - 1) * t ^ (σ + β - 3) with hu
  set v : ℝ → ℝ := fun t => A * t ^ (σ - 1 - β) with w573381
  have hI1 : IntegrableOn u (Ioc 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := σ + β - 3)
      (by linarith)).1).const_mul _
  have hI2 : IntegrableOn v (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT).const_mul _
  set F : ℝ → ℝ := (Ioc 0 T).indicator u + (Ioi T).indicator v with hF
  have w548380 : Integrable F :=
    (hI1.integrable_indicator measurableSet_Ioc).add (hI2.integrable_indicator measurableSet_Ioi)
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    refine add_nonneg (indicator_nonneg (fun t ht => ?_) t) (indicator_nonneg (fun t ht => ?_) t)
    · have : 0 < t := ht.1
      positivity
    · have : 0 < t := hT.trans ht
      positivity
  have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ‖(t : ℂ) ^ (s - 1) • g t‖ ≤ F t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    by_cases htT : t ≤ T
    · have w261015 : F t = u t := by
        simp [hF, indicator, ht, htT, not_lt.mpr htT]
      rw [w261015, hu]
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * (A * m ^ (β - 1) * t ^ (β - 2)) := by
            gcongr; exact h2 t ht
        _ = A * m ^ (β - 1) * t ^ (σ + β - 3) := by
            rw [show σ + β - 3 = (σ - 1) + (β - 2) by ring, rpow_add ht]; ring
    · rw [not_le] at htT
      have w261015 : F t = v t := by
        simp [hF, indicator, htT, not_le.mpr htT]
      rw [w261015, w573381]
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * (A * t ^ (-β)) := by gcongr; exact h1 t ht
        _ = A * t ^ (σ - 1 - β) := by
            rw [show σ - 1 - β = (σ - 1) + (-β) by ring, rpow_add ht]; ring
  have hu_int : ∫ t in Ioc 0 T, u t = A * m ^ (β - 1) * (T ^ (σ + β - 2) / (σ + β - 2)) := by
    rw [hu, integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith)]
    congr 2 <;> ring_nf
  have hv_int : ∫ t in Ioi T, v t = A * (T ^ (σ - β) / (β - σ)) := by
    rw [w573381, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT]
    rw [show σ - 1 - β + 1 = -(β - σ) by ring, div_neg, neg_div, neg_neg, neg_sub]
  have e1 : m ^ (β - 1) * T ^ (σ + β - 2) = m ^ ((β - σ) / 2) := by
    rw [w954161, ← rpow_mul hm0.le, ← rpow_add hm0]; congr 1; ring
  have e2 : T ^ (σ - β) = m ^ ((β - σ) / 2) := by
    rw [w954161, ← rpow_mul hm0.le]; congr 1; ring
  have w076856 : 0 ≤ m ^ ((β - σ) / 2) := by positivity
  have w120795 := mul_nonneg hA w076856
  calc ‖mellin g s‖ = ‖∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • g t‖ := rfl
    _ ≤ ∫ t in Ioi 0, F t := norm_integral_le_of_norm_le w548380.integrableOn hbound
    _ ≤ ∫ t, F t := setIntegral_le_integral w548380 (Filter.Eventually.of_forall hF0)
    _ = A * m ^ (β - 1) * (T ^ (σ + β - 2) / (σ + β - 2)) + A * (T ^ (σ - β) / (β - σ)) := by
      rw [hF]
      simp only [Pi.add_apply]
      rw [integral_add (hI1.integrable_indicator measurableSet_Ioc)
        (hI2.integrable_indicator measurableSet_Ioi), integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioi, hu_int, hv_int]
    _ = A * m ^ ((β - σ) / 2) / (σ + β - 2) + A * m ^ ((β - σ) / 2) / (β - σ) := by
      rw [e2, ← e1]; ring
    _ ≤ 4 * (A * m ^ ((β - σ) / 2)) + 4 * (A * m ^ ((β - σ) / 2)) := by
      gcongr
      · rw [div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = 8 * A * m ^ ((β - σ) / 2) := by ring

private lemma w525924 {D : ℕ → ℕ} (hD : w990293 D) (n : ℕ) {M : ℕ}
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : w669086 f a) (ha : w041862 a)
    (τ : ℍ) : ‖f τ‖ ≤ D n * τ.im ^ (-(3 / 2 + 1 / ((n : ℝ) + 1))) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hK : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
  have h := w896048 f a hf (b := 1 / 2 + δ) (K := D n) (by positivity) hK
    (fun m => ?_) τ
  · have hb : ((1 / 2 + δ) / π) ^ (1 / 2 + δ) ≤ 1 := by
      refine rpow_le_one (by positivity) ?_ (by positivity)
      rw [div_le_one pi_pos]; linarith [pi_gt_three]
    have hπ : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
    have hY : 0 ≤ τ.im ^ (-(3 / 2 + δ)) := rpow_nonneg τ.im_pos.le _
    rw [show -(1 / 2 + δ + 1) = -(3 / 2 + δ) by ring] at h
    calc ‖f τ‖ ≤ (D n : ℝ) * ((1 / 2 + δ) / π) ^ (1 / 2 + δ) / π * τ.im ^ (-(3 / 2 + δ)) := h
      _ = (D n : ℝ) * ((1 / 2 + δ) / π) ^ (1 / 2 + δ) * (1 / π) * τ.im ^ (-(3 / 2 + δ)) := by
          ring
      _ ≤ (D n : ℝ) * 1 * 1 * τ.im ^ (-(3 / 2 + δ)) := by gcongr
      _ = (D n : ℝ) * τ.im ^ (-(3 / 2 + δ)) := by ring
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := ha 0
      simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul] at h0
      rw [Nat.cast_zero, zero_rpow (by positivity), mul_zero]
      exact h0
    · calc |(a m : ℝ)| ≤ m.divisors.card * √m := ha m
        _ ≤ D n * (m : ℝ) ^ δ * (m : ℝ) ^ (1 / 2 : ℝ) := by
            rw [sqrt_eq_rpow]; gcongr; exact hD n m hm
        _ = D n * (m : ℝ) ^ (1 / 2 + δ) := by
            rw [mul_assoc, ← rpow_add' (Nat.cast_nonneg m) (by positivity), add_comm]

private lemma w842687 (hΓ : w219795 w868479)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 4) : ‖(Complex.Gamma s)⁻¹‖ ≤ 3 ^ 44 := by
  have w795422 := Complex.abs_re_le_norm (s - 1)
  have w588651 := Complex.abs_im_le_norm (s - 1)
  rw [Complex.sub_re, Complex.one_re] at w795422
  rw [Complex.sub_im, Complex.one_im, sub_zero] at w588651
  have h1 : 0 ≤ s.re := by linarith [(abs_le.mp (w795422.trans hs)).1]
  have h2 : s.re ≤ 12 := by linarith [(abs_le.mp (w795422.trans hs)).2]
  have he : exp (1 : ℝ) ≤ 3 := by linarith [exp_one_lt_d9]
  calc ‖(Complex.Gamma s)⁻¹‖ ≤ exp ((w868479 : ℝ) * (1 + |s.im|)) := hΓ s h1 h2
    _ ≤ exp ((44 : ℕ) * 1) := by
        rw [exp_le_exp]; simp only [w868479]; push_cast; linarith [w588651.trans hs]
    _ = exp 1 ^ 44 := by rw [exp_nat_mul]
    _ ≤ 3 ^ 44 := by gcongr

theorem w804363 : w702093 := by
  intro D w570133 hDiv hΓ n M f a G hM hf ha hG hF s hs
  have hA := w525924 hDiv n f a hf ha
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w522544 : 0 < δ := by positivity
  have w013169 : 1 / ((n : ℝ) + 4) ≤ δ := one_div_le_one_div_of_le (by positivity) (by linarith)
  have w653026 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hσ : |s.re - 1| ≤ 1 / ((n : ℝ) + 4) := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hσ1 : 3 / 4 ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hσ2 : s.re ≤ 5 / 4 := by linarith [(abs_le.mp hσ).2]
  have w643469 : 1 - δ ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w596787 := w545459 (g := fun t : ℝ => f (ofComplex (Complex.I * t))) (A := (D n : ℝ))
    (β := 3 / 2 + δ) hM1 (Nat.cast_nonneg _) (by linarith) hσ1 hσ2
    (fun t ht => by
      have := hA (ofComplex (Complex.I * t))
      rwa [w909406 ht] at this)
    (fun t ht => w128104 hM f hF hA ht)
  rw [((w570133 M f a hM hf).2 G hG s).2, div_eq_mul_inv, norm_mul, norm_mul,
    show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have w417284 : ‖(Complex.Gamma s)⁻¹‖ ≤ 3 ^ 44 :=
    w842687 hΓ (hs.trans w653026)
  have h2π : (2 * π) ^ s.re ≤ (2 * π) ^ (2 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by nlinarith [pi_gt_three]) (by linarith)
  have w462571 : (M : ℝ) ^ ((3 / 2 + δ - s.re) / 2) ≤ (M : ℝ) ^ (1 / 4 + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hpi : (2 * π) ^ (2 : ℝ) * 8 ≤ 320 := by
    rw [rpow_two]
    nlinarith [pi_lt_d2, pi_pos, mul_self_lt_mul_self pi_pos.le pi_lt_d2]
  have w390344 : 0 ≤ (M : ℝ) ^ (1 / 4 + δ) := by positivity
  unfold w001400
  push_cast
  calc (2 * π) ^ s.re * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ (2 * π) ^ (2 : ℝ) * 3 ^ 44 * (8 * (D n : ℝ) * (M : ℝ) ^ (1 / 4 + δ)) := by
        gcongr
        exact w596787.trans (by gcongr)
    _ = ((2 * π) ^ (2 : ℝ) * 8) * 3 ^ 44 * (D n : ℝ) * (M : ℝ) ^ (1 / 4 + δ) := by ring
    _ ≤ 320 * 3 ^ 44 * (D n : ℝ) * (M : ℝ) ^ (1 / 4 + δ) := by gcongr
    _ = _ := by norm_num

end w387988
