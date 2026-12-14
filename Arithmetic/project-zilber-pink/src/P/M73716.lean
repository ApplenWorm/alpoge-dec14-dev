import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338
import P.M21178

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

private lemma w845501 (x : ℝ) (hx : 2 ≤ x) (t : ℝ)
    (ht : t ∉ Set.Icc (1 : ℝ) x) : w168869 x t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  unfold w168869
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; rcases ht with h | h <;> linarith)

private lemma w554509 (x : ℝ) (hx : 2 ≤ x) :
    Continuous (fun t : ℝ => w262424 x (2 + t * I)) := by
  have w713276 : ∀ t : ℝ, (2 + t * I : ℂ) ≠ 0 ∧ (2 + t * I : ℂ) ≠ -1 := by
    intro t
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  have heq : (fun t : ℝ => w262424 x (2 + t * I)) = fun t : ℝ =>
      (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ ((2 + t * I) + 1) + (x : ℂ) ^ ((2 + t * I) + 1)) /
        ((2 + t * I) * ((2 + t * I) + 1)) := by
    funext t
    exact w348371 x hx _ (w713276 t).1 (w713276 t).2
  rw [heq]
  have hc : Continuous (fun t : ℝ => (2 + t * I : ℂ) + 1) := by fun_prop
  have hx0 : (x : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine Continuous.div ?_ ?_ ?_
  · refine Continuous.add (Continuous.sub continuous_const
      (Continuous.mul continuous_const (hc.const_cpow (Or.inl two_ne_zero)))) ?_
    exact hc.const_cpow (Or.inl hx0)
  · fun_prop
  · intro t
    refine mul_ne_zero (w713276 t).1 ?_
    intro h
    have := congrArg Complex.re h
    norm_num at this

theorem w199427 (x : ℝ) (hx : 2 ≤ x) : Integrable (fun t : ℝ => w262424 x (2 + t * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ 3 + 9 * x))
    (w554509 x hx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have := w384759 x hx t
  rw [div_eq_mul_inv] at this
  exact this

private lemma w749302 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    mellin (fun t : ℝ => ((w168869 x t : ℝ) : ℂ)) s = w262424 x s := by
  unfold mellin w262424
  rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t (ht : t ∈ Set.Ioc (1 : ℝ) x) => (show (0 : ℝ) < t from lt_trans one_pos ht.1))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [smul_eq_mul]
    ring
  · intro t ht
    have h0 : w168869 x t = 0 := by
      have hn : ¬ (1 < t ∧ t ≤ x) := ht.2
      unfold w168869
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact hn ⟨by linarith, by linarith⟩)
    simp [h0]

theorem w489249 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(2 + t * I)) * w262424 x (2 + t * I) = 2 * Real.pi * (w168869 x u : ℂ) := by
  have hcont : Continuous (fun t : ℝ => ((w168869 x t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (w590261 x hx)
  have hf : MellinConvergent (fun t : ℝ => ((w168869 x t : ℝ) : ℂ)) ((2 : ℝ) : ℂ) := by
    unfold MellinConvergent
    have w990265 : (fun t : ℝ => (t : ℂ) ^ (((2 : ℝ) : ℂ) - 1) • ((w168869 x t : ℝ) : ℂ)) =
        fun t : ℝ => (t : ℂ) * ((w168869 x t : ℝ) : ℂ) := by
      funext t
      norm_num
    rw [w990265]
    refine Integrable.integrableOn ?_
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := x)) fun t ht => ?_
    simp [w845501 x hx t ht]
  have hFf : VerticalIntegrable (mellin (fun t : ℝ => ((w168869 x t : ℝ) : ℂ))) 2 := by
    unfold VerticalIntegrable
    simp only [w749302 x hx, Complex.ofReal_ofNat]
    exact w199427 x hx
  have key := mellinInv_mellin_eq 2 (fun t : ℝ => ((w168869 x t : ℝ) : ℂ)) hu hf hFf
    hcont.continuousAt
  simp only [mellinInv, w749302 x hx, Complex.ofReal_ofNat, smul_eq_mul,
    Complex.real_smul] at key
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero two_ne_zero this
  rw [← key]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hπ, one_mul]

end v359570
end Core
end v648205
