module
public import P.M66928
import P.M83410
import P.M20853
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm

private lemma w909406 {t : ℝ} (ht : 0 < t) : (ofComplex (Complex.I * t)).im = t := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  simp [UpperHalfPlane.im]

private lemma w128104 {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (hF : w917580 f) {Φ : ℝ → ℝ} (hA : ∀ τ : ℍ, ‖f τ‖ ≤ Φ τ.im)
    {t : ℝ} (ht : 0 < t) :
    ‖f (ofComplex (Complex.I * t))‖ ≤ M * (1 / ((M : ℝ) * t)) ^ 2 * Φ (1 / ((M : ℝ) * t)) := by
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
      ≤ 1 * (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * Φ τ.im := by gcongr; exact hA τ
    _ = (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * Φ (1 / ((M : ℝ) * t)) := by rw [w827820]; ring

private lemma w545459 {g : ℝ → ℂ} {A β m : ℝ} {s : ℂ} (hm : 1 ≤ m) (hA : 0 ≤ A)
    (hβ : 3 / 2 ≤ β) (hσ1 : 3 / 4 ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (h1 : ∀ t : ℝ, m ^ (-(1 / 2) : ℝ) < t → ‖g t‖ ≤ A * t ^ (-β))
    (h2 : ∀ t : ℝ, 0 < t → t ≤ m ^ (-(1 / 2) : ℝ) → ‖g t‖ ≤ A * m ^ (β - 1) * t ^ (β - 2)) :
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
            gcongr; exact h2 t ht htT
        _ = A * m ^ (β - 1) * t ^ (σ + β - 3) := by
            rw [show σ + β - 3 = (σ - 1) + (β - 2) by ring, rpow_add ht]; ring
    · rw [not_le] at htT
      have w261015 : F t = v t := by
        simp [hF, indicator, htT, not_le.mpr htT]
      rw [w261015, w573381]
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * (A * t ^ (-β)) := by gcongr; exact h1 t htT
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

private lemma w078178 {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private lemma w547927 {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have hc := Real.convexOn_Gamma.le_on_segment (x := 1 / 2) (y := 2) (z := x)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
    (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one_half_eq, Real.Gamma_two] at hc
  have hpi : √π ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [pi_le_four])
  exact hc.trans (max_le hpi (by norm_num))

private lemma w432035 (z : ℂ) : ‖Complex.cos z‖ ≤ exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ exp |z.im| := by
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (by simpa using neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ exp |z.im| := by
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (by simpa using le_abs_self z.im)
  rw [Complex.cos, norm_div, Complex.norm_two]
  have h3 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

private lemma w452924 {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z‖ ≤ 3 * ‖z‖ := by
  have w054977 := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin) (C := 3)
    (s := Metric.closedBall (0 : ℂ) 1) (x := 0) (y := z)
    (fun w _ => Complex.differentiable_sin.differentiableAt) ?_ (convex_closedBall 0 1)
    (Metric.mem_closedBall_self zero_le_one) (by simpa using hz)
  · simpa using w054977
  · intro w hw
    rw [Complex.deriv_sin]
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    calc ‖Complex.cos w‖ ≤ exp |w.im| := w432035 w
      _ ≤ exp 1 := exp_le_exp.mpr ((Complex.abs_im_le_norm w).trans hw')
      _ ≤ 3 := by linarith [exp_one_lt_d9]

private lemma w262311 {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 4) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ 6 := by
  by_cases hs1 : s = 1
  · rw [hs1, Complex.Gamma_one, inv_one, norm_one]; norm_num
  have w025856 : ∀ k : ℤ, s ≠ k := by
    intro k hk
    apply hs1
    have h := hs
    rw [hk, show ((k : ℂ) - 1) = (((k - 1 : ℤ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs] at h
    have h' : |((k - 1 : ℤ) : ℝ)| < 1 := by linarith
    have h'' : |k - 1| < 1 := by exact_mod_cast h'
    have w578897 : k = 1 := by have := Int.abs_lt_one_iff.mp h''; omega
    rw [hk, w578897]; simp
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have w841675 : Complex.sin (π * s) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    apply w025856 k
    apply mul_left_cancel₀ hpi
    rw [hk]
    ring
  have hG : Complex.Gamma s ≠ 0 := by
    intro h0
    have := Complex.Gamma_mul_Gamma_one_sub s
    rw [h0, zero_mul] at this
    exact (div_ne_zero hpi w841675) this.symm
  have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (π * s) / π := by
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have h1 : Complex.Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
      rw [← hrefl]
      field_simp
    rw [h1]
    field_simp
  set w := 1 - s with w381514
  have hw0 : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hwn : ‖w‖ ≤ 1 / 4 := by rw [w381514, norm_sub_rev]; exact hs
  have w221939 : Complex.sin (π * s) = Complex.sin (π * w) := by
    rw [show (π : ℂ) * s = π - π * w by rw [w381514]; ring, Complex.sin_pi_sub]
  have w492421 : ‖Complex.Gamma w‖ * ‖w‖ = ‖Complex.Gamma (w + 1)‖ := by
    rw [Complex.Gamma_add_one w hw0, norm_mul, mul_comm]
  have w795422 : (w + 1).re = 2 - s.re := by
    simp only [w381514, Complex.add_re, Complex.sub_re, Complex.one_re]; ring
  have hσ := Complex.abs_re_le_norm (s - 1)
  rw [Complex.sub_re, Complex.one_re] at hσ
  have hσ' := abs_le.mp (hσ.trans hs)
  have w032021 : ‖Complex.Gamma (w + 1)‖ ≤ 2 :=
    (w078178 (by rw [w795422]; linarith)).trans
      (w547927 (by rw [w795422]; linarith) (by rw [w795422]; linarith))
  have w760032 : ‖(π : ℂ) * w‖ = π * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  have w547555 : ‖Complex.sin (π * w)‖ ≤ 3 * (π * ‖w‖) := by
    have h := w452924 (z := π * w) (by
      rw [w760032]; nlinarith [pi_le_four, norm_nonneg w, pi_pos])
    rwa [w760032] at h
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, w221939]
  calc ‖Complex.Gamma w‖ * ‖Complex.sin (π * w)‖ / π
      ≤ ‖Complex.Gamma w‖ * (3 * (π * ‖w‖)) / π := by gcongr
    _ = 3 * (‖Complex.Gamma w‖ * ‖w‖) := by field_simp
    _ ≤ 3 * 2 := by rw [w492421]; gcongr
    _ = 6 := by norm_num

private lemma w877953 {M x : ℝ} (hM1 : 1 ≤ M) (hx : 0 < x) (w755455 : x ≤ M) :
    log (1 + x) ≤ 1 + log M := by
  have hM : 0 < M := hx.trans_le w755455
  calc log (1 + x) ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
    _ = log 2 + log M := log_mul (by norm_num) hM.ne'
    _ ≤ 1 + log M := by linarith [log_two_lt_d9]

private lemma w317577 {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (G : ℂ → ℂ) (hf : w669086 f a) (ha : w041862 a) (hG : w682200 a G)
    (hF : w917580 f) {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / (4 * (1 + log M))) :
    ‖G s‖ ≤ 10 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w931902 : (0 : ℝ) < M := by linarith
  have w823810 : 0 ≤ log (M : ℝ) := log_nonneg hM1
  set L := 1 + log (M : ℝ) with hL
  have w831488 : 1 ≤ L := by linarith
  have hρ : 1 / (4 * L) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ : |s.re - 1| ≤ 1 / (4 * L) := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hσ1 : 3 / 4 ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hσ2 : s.re ≤ 5 / 4 := by linarith [(abs_le.mp hσ).2]
  have w643469 : 1 - 1 / (4 * L) ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hfb := w679563 f a hf ha
  have w857782 : (M : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have w171548 : (M : ℝ) ^ (-1 : ℝ) ≤ (M : ℝ) ^ (-(1 / 2) : ℝ) :=
    rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have w218236 : (M : ℝ) ^ (-1 : ℝ) * M = 1 := by
    rw [rpow_neg_one, inv_mul_cancel₀ w931902.ne']
  have h1 : ∀ t : ℝ, (M : ℝ) ^ (-(1 / 2) : ℝ) < t →
      ‖f (ofComplex (Complex.I * t))‖ ≤ L * t ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have w846707 : 0 < t := (rpow_pos_of_pos w931902 _).trans ht
    have h := hfb (ofComplex (Complex.I * t))
    rw [w909406 w846707] at h
    have hinv : 1 / t ≤ M := by
      rw [div_le_iff₀ w846707]
      calc (1 : ℝ) = (M : ℝ) ^ (-1 : ℝ) * M := w218236.symm
        _ ≤ t * M := mul_le_mul_of_nonneg_right (w171548.trans ht.le) w931902.le
        _ = M * t := mul_comm _ _
    calc ‖f (ofComplex (Complex.I * t))‖ ≤ t ^ (-(3 / 2) : ℝ) * log (1 + 1 / t) := h
      _ ≤ t ^ (-(3 / 2) : ℝ) * L := by
          gcongr; exact w877953 hM1 (by positivity) hinv
      _ = L * t ^ (-(3 / 2 : ℝ)) := by ring
  have h2 : ∀ t : ℝ, 0 < t → t ≤ (M : ℝ) ^ (-(1 / 2) : ℝ) →
      ‖f (ofComplex (Complex.I * t))‖ ≤
        L * (M : ℝ) ^ ((3 / 2 : ℝ) - 1) * t ^ ((3 / 2 : ℝ) - 2) := by
    intro t ht htT
    have h := w128104 hM f hF
      (Φ := fun Y => Y ^ (-(3 / 2) : ℝ) * log (1 + 1 / Y)) hfb ht
    simp only [one_div_one_div] at h
    have hu : 0 < (M : ℝ) * t := mul_pos w931902 ht
    have hu1 : (M : ℝ) * t ≤ M := by nlinarith
    have w463900 := w877953 hM1 hu hu1
    have e1 : ((M : ℝ) * t) ^ (3 / 2 : ℝ) = ((M : ℝ) * t) ^ 2 * ((M : ℝ) * t) ^ (-(1 / 2) : ℝ) := by
      rw [← rpow_natCast, ← rpow_add hu]; norm_num
    have e2 : ((M : ℝ) * t) ^ (-(1 / 2) : ℝ) = (M : ℝ) ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) :=
      mul_rpow w931902.le ht.le
    have w694113 : (M : ℝ) * (M : ℝ) ^ (-(1 / 2) : ℝ) = (M : ℝ) ^ ((3 / 2 : ℝ) - 1) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 + (-(1 / 2)) by norm_num, rpow_add w931902, rpow_one]
    have key : (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * (1 / ((M : ℝ) * t)) ^ (-(3 / 2) : ℝ) =
        (M : ℝ) ^ ((3 / 2 : ℝ) - 1) * t ^ ((3 / 2 : ℝ) - 2) := by
      rw [one_div, inv_rpow hu.le, rpow_neg hu.le, inv_inv, e1, e2, ← w694113,
        show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num]
      field_simp
    calc ‖f (ofComplex (Complex.I * t))‖
        ≤ (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 *
            ((1 / ((M : ℝ) * t)) ^ (-(3 / 2) : ℝ) * log (1 + (M : ℝ) * t)) := h
      _ ≤ (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * ((1 / ((M : ℝ) * t)) ^ (-(3 / 2) : ℝ) * L) := by
          gcongr
      _ = L * ((M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * (1 / ((M : ℝ) * t)) ^ (-(3 / 2) : ℝ)) := by
          ring
      _ = L * (M : ℝ) ^ ((3 / 2 : ℝ) - 1) * t ^ ((3 / 2 : ℝ) - 2) := by rw [key]; ring
  have w596787 := w545459 (g := fun t : ℝ => f (ofComplex (Complex.I * t))) (A := L)
    (β := 3 / 2) hM1 (by linarith) le_rfl hσ1 hσ2 h1 h2
  have w595378 := ((w266477 M f a hM hf).2 G hG s).2
  rw [w595378, div_eq_mul_inv, norm_mul, norm_mul,
    show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have w417284 : ‖(Complex.Gamma s)⁻¹‖ ≤ 6 := w262311 (hs.trans hρ)
  have h2π : (2 * π) ^ s.re ≤ 40 := by
    calc (2 * π) ^ s.re ≤ (2 * π) ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by nlinarith [pi_gt_three]) (by linarith)
      _ ≤ 40 := by rw [rpow_two]; nlinarith [pi_lt_d2, pi_pos]
  have w740289 : (M : ℝ) ^ (1 / (8 * L)) ≤ 2 := by
    rw [rpow_def_of_pos w931902]
    calc exp (log M * (1 / (8 * L))) ≤ exp (log 2) := by
          rw [exp_le_exp]
          have : log (M : ℝ) * (1 / (8 * L)) ≤ 1 / 8 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
          linarith [log_two_gt_d9]
      _ = 2 := exp_log (by norm_num)
  have w462571 : (M : ℝ) ^ ((3 / 2 - s.re) / 2) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    calc (M : ℝ) ^ ((3 / 2 - s.re) / 2) ≤ (M : ℝ) ^ (1 / 4 + 1 / (8 * L)) := by
          apply rpow_le_rpow_of_exponent_le hM1
          have : 1 / (8 * L) = (1 / (4 * L)) / 2 := by field_simp; ring
          rw [this]; linarith
      _ = (M : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / (8 * L)) := rpow_add w931902 _ _
      _ ≤ (M : ℝ) ^ (1 / 4 : ℝ) * 2 := by gcongr
      _ = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by ring
  have w627551 : 0 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by positivity
  calc (2 * π) ^ s.re * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ 40 * 6 * (8 * L * (2 * (M : ℝ) ^ (1 / 4 : ℝ))) := by
        gcongr
        exact w596787.trans (by gcongr)
    _ = 3840 * (M : ℝ) ^ (1 / 4 : ℝ) * L := by ring
    _ ≤ 10 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ) * L := by gcongr; norm_num

private lemma w195985 {G : ℂ → ℂ} (hG : Differentiable ℂ G) (r : ℕ) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ B) :
    ‖iteratedDeriv r G 1‖ ≤ r.factorial * B / ρ ^ r :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hρ hG.diffContOnCl
    fun z hz => hB z (mem_sphere_iff_norm.1 hz).le

theorem w265879 : w082114 := by
  intro r M f a G hM hf ha hG hF
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w831488 : 1 ≤ 1 + log (M : ℝ) := by linarith [log_nonneg hM1]
  have w262360 : 0 < 1 + log (M : ℝ) := by linarith
  have hρ : 0 < 1 / (4 * (1 + log (M : ℝ))) := by positivity
  have h := w195985 hG.1 r hρ
    (fun s hs => w317577 hM f a G hf ha hG hF hs)
  calc ‖iteratedDeriv r G 1‖
      ≤ r.factorial * (10 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M)) /
          (1 / (4 * (1 + log (M : ℝ)))) ^ r := h
    _ = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1) := by
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow, pow_succ]
      ring

end w387988
