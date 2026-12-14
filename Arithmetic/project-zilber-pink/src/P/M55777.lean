import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338
import P.M21178
import P.M96723
import P.M64313
import P.M29839

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

private lemma w450927 (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def w674759 (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def w298886 (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  w674759 r k t * w262424 x (2 + t * I)

private noncomputable def w067630 (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma w464264 (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖w674759 r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have w795422 : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have w588651 : z.im = t := by simp [hz]
  have w370123 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w227885 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have w333658 : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [w795422] at this
    simp at this
    linarith
  have w532320 : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : w674759 r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold w674759
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, w795422, w588651]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    w450927 _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have w350689 : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have w342257 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have w423175 : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have w190203 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have w143865 : 0 < ‖z‖ := norm_pos_iff.mpr w333658
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, w423175, hn2, w342257]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 w190203]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ w190203]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma w254528 : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), w450927 _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have w342257 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [w342257]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma w127648 (x : ℝ) (r k : ℕ) (t : ℝ) :
    w298886 x r k t = (1 / (2 * ((k : ℂ) + 1))) * w262424 x (2 + t * I) -
      w262424 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold w298886 w674759
  ring

private lemma w420165 (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have w370123 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w227885 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma w739825 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (w298886 x r k) := by
  have : w298886 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * w262424 x (2 + t * I) -
      w262424 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (w127648 x r k)
  rw [this]
  exact ((w199427 x hx).const_mul _).sub
    (w307097 x hx _ (w420165 r k))

private lemma w649391 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, w298886 x r k t = -(2 * Real.pi) * w262424 x (-(2 * (k : ℂ) + r)) := by
  have : w298886 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * w262424 x (2 + t * I) -
      w262424 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (w127648 x r k)
  rw [this, integral_sub ((w199427 x hx).const_mul _)
    (w307097 x hx _ (w420165 r k)), integral_const_mul,
    w985565 x hx, w979962 x hx _ (w420165 r k)]
  ring

private lemma w566626 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖w298886 x r k t‖ ≤ w067630 x k t := by
  unfold w298886 w067630
  calc ‖w674759 r k t * w262424 x (2 + t * I)‖ = ‖w674759 r k t‖ * ‖w262424 x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (w464264 r hr k t) (w384759 x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma w875738 :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma w254597 (x : ℝ) (t : ℝ) : Summable (fun k => w067630 x k t) := by
  unfold w067630
  exact (w875738.mul_right _).mul_left _

private lemma w102077 (x : ℝ) : Integrable (fun t => ∑' k, w067630 x k t) := by
  have : (fun t => ∑' k, w067630 x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold w067630
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact w254528.const_mul _

private lemma w633389 (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => w298886 x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * w262424 x (2 + t * I)) := by
  have w795422 : 0 < (2 + t * I + (r : ℂ)).re := by
    have w227885 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (v463025.w528705 _ w795422).mul_right _

private lemma w773665 (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * w262424 x (2 + t * I) = ∑' k, w298886 x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * w262424 x (2 + t * I) := by
  rw [(w633389 x r t).tsum_eq]
  ring

private lemma w553541 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, w298886 x r k t) := by
  refine Integrable.mono' (w102077 x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, w298886 x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (w739825 x hx r k).1)
      (ae_of_all _ fun t => (w633389 x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖w298886 x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => w566626 x hx r hr k t)
        (w254597 x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => w566626 x hx r hr k t) hs (w254597 x t))

theorem w118118 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * w262424 x (2 + t * I)) := by
  simp_rw [w773665 x r]
  exact (w553541 x hx r hr).sub ((w199427 x hx).const_mul _)

theorem w855670 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * w262424 x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + r)) := by
  simp_rw [w773665 x r]
  rw [integral_sub (w553541 x hx r hr) ((w199427 x hx).const_mul _),
    integral_const_mul, w985565 x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => w067630 x k t)
    (fun k => (w739825 x hx r k).1)
    (fun k => ae_of_all _ fun t => w566626 x hx r hr k t)
    (ae_of_all _ fun t => w254597 x t) (w102077 x)
    (ae_of_all _ fun t => (w633389 x r t).summable.hasSum)
  simp_rw [w649391 x hx r] at h
  exact h.unique (((w978899 x hx r hr).of_norm).hasSum.mul_left _)

end v359570
end Core
end v648205
