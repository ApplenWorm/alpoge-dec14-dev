module

public import P.M82095
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace w920300.w450216

open Complex MeasureTheory

namespace w545867

theorem w413270 {u : ℝ} (hu : u ≠ 0) :
    Integrable (fun t : ℝ => u / (u ^ 2 + t ^ 2)) ∧
      ∫ t : ℝ, u / (u ^ 2 + t ^ 2) = Real.pi * (|u| / u) := by
  have w167635 : (fun t : ℝ => u / (u ^ 2 + t ^ 2)) = fun t => u⁻¹ * (1 + (t / u) ^ 2)⁻¹ := by
    funext t
    have h2 : 0 < u ^ 2 := by positivity
    have e : 1 + (t / u) ^ 2 = (u ^ 2 + t ^ 2) / u ^ 2 := by
      field_simp
    rw [e, inv_div]
    field_simp
  rw [w167635]
  refine ⟨(integrable_inv_one_add_sq.comp_div hu).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, smul_eq_mul]
  ring

theorem w338703 {u : ℝ} (hu : u ≠ 0) (t : ℝ) : (u : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hu this

theorem w363726 {c K : ℝ} (hc1 : c - 1 ≠ 0) (w009678 : c + 1 ≠ 0) (hK : 0 < K)
    (hb : ∀ t : ℝ, 4 * (1 + t ^ 2) ^ 2 ≤ K ^ 2 * (((c - 1) ^ 2 + t ^ 2) * ((c + 1) ^ 2 + t ^ 2))) :
    Integrable (fun t : ℝ => (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))) ∧
      ∫ t : ℝ, (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1)) =
        ((Real.pi * (|c - 1| / (c - 1)) - Real.pi * (|c + 1| / (c + 1)) : ℝ) : ℂ) := by
  have hx : ∀ t : ℝ, (c : ℂ) + t * I - 1 = ((c - 1 : ℝ) : ℂ) + t * I := fun t => by push_cast; ring
  have hy : ∀ t : ℝ, (c : ℂ) + t * I + 1 = ((c + 1 : ℝ) : ℂ) + t * I := fun t => by push_cast; ring
  have hdom : ∀ t : ℝ, ‖(2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    intro t
    have hA : 0 < (c - 1) ^ 2 + t ^ 2 := by positivity
    have hB : 0 < (c + 1) ^ 2 + t ^ 2 := by positivity
    have h1t : 0 < 1 + t ^ 2 := by positivity
    set s := Real.sqrt ((c - 1) ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) with hs
    have hs0 : 0 < s := by positivity
    have w344415 : s ^ 2 = ((c - 1) ^ 2 + t ^ 2) * ((c + 1) ^ 2 + t ^ 2) := by
      rw [hs, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
    have e : ‖(2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))‖ = 2 / s := by
      rw [hx, hy, norm_div, norm_mul, Complex.norm_add_mul_I, Complex.norm_add_mul_I, hs]
      norm_num
    have key : 2 * (1 + t ^ 2) ≤ K * s := by
      have h4 : (2 * (1 + t ^ 2)) ^ 2 ≤ (K * s) ^ 2 := by
        have e2 : (K * s) ^ 2 = K ^ 2 * (((c - 1) ^ 2 + t ^ 2) * ((c + 1) ^ 2 + t ^ 2)) := by
          rw [mul_pow, w344415]
        rw [e2]
        nlinarith [hb t]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4
    rw [e, ← div_eq_mul_inv, div_le_div_iff₀ hs0 h1t]
    exact key
  have hmeas : Measurable fun t : ℝ => (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1)) := by
    fun_prop
  have hint : Integrable (fun t : ℝ => (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))) :=
    (integrable_inv_one_add_sq.const_mul K).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  refine ⟨hint, ?_⟩
  set F : ℂ := ∫ t : ℝ, (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1)) with hF
  have hodd : ∀ t : ℝ, (2 : ℂ) / ((c + ((-t : ℝ) : ℂ) * I - 1) * (c + ((-t : ℝ) : ℂ) * I + 1)) =
      (starRingEnd ℂ) ((2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))) := by
    intro t
    simp only [map_div₀, map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_one, Complex.ofReal_neg]
    ring_nf
  have hconj : (starRingEnd ℂ) F = F := by
    rw [hF, ← integral_conj]
    simp_rw [← hodd]
    exact integral_neg_eq_self (fun t : ℝ => (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))) volume
  have w074376 : ((F.re : ℝ) : ℂ) = F := Complex.conj_eq_iff_re.1 hconj
  have w167635 : ∀ t : ℝ, ((2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))).re =
      (c - 1) / ((c - 1) ^ 2 + t ^ 2) - (c + 1) / ((c + 1) ^ 2 + t ^ 2) := by
    intro t
    have h1 := w338703 hc1 t
    have h2 := w338703 w009678 t
    have e : (2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1)) =
        (((c - 1 : ℝ) : ℂ) + t * I)⁻¹ - (((c + 1 : ℝ) : ℂ) + t * I)⁻¹ := by
      rw [hx, hy]
      field_simp
      push_cast
      ring
    rw [e, Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_add_mul_I,
      Complex.normSq_add_mul_I]
    simp
  have w795422 : ∫ t : ℝ, ((2 : ℂ) / ((c + t * I - 1) * (c + t * I + 1))).re = F.re := by
    rw [hF]
    exact integral_re hint
  obtain ⟨w674330, v1⟩ := w413270 hc1
  obtain ⟨w399631, v2⟩ := w413270 w009678
  have w107972 : F.re = Real.pi * (|c - 1| / (c - 1)) - Real.pi * (|c + 1| / (c + 1)) := by
    rw [← w795422]
    simp_rw [w167635]
    rw [integral_sub w674330 w399631, v1, v2]
  rw [← w074376, w107972]

end w545867

theorem w410544 :
    Integrable (fun t : ℝ => (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1))) ∧
    Integrable (fun t : ℝ => (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1))) ∧
    1 / (2 * Real.pi) * (∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1))) -
      1 / (2 * Real.pi) * (∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1))) = 1 := by
  obtain ⟨w399631, v2⟩ := w545867.w363726 (c := 2) (K := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t => by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)])
  obtain ⟨w514551, v3⟩ := w545867.w363726 (c := 3 / 5) (K := 5) (by norm_num) (by norm_num) (by norm_num)
    (fun t => by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)])
  have r2 : (Real.pi * (|(2 : ℝ) - 1| / (2 - 1)) - Real.pi * (|(2 : ℝ) + 1| / (2 + 1)) : ℝ) = 0 := by
    norm_num
  have w080042 : (Real.pi * (|(3 / 5 : ℝ) - 1| / (3 / 5 - 1)) - Real.pi * (|(3 / 5 : ℝ) + 1| / (3 / 5 + 1)) : ℝ) =
      -2 * Real.pi := by
    rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]
    field_simp
    ring
  rw [r2] at v2
  rw [w080042] at v3
  push_cast at w399631 v2 w514551 v3
  refine ⟨w399631, w514551, ?_⟩
  rw [v2, v3]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

end w920300.w450216
