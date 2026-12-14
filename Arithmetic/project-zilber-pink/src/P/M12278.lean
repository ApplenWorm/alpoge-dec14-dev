module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

theorem w718789 {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {a b r : ℝ}
    (hr : 0 < r) (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hle : ∀ t > 0, ‖φ t‖ ≤ (a + b * t) * rexp (-r * t)) : IntegrableOn φ (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => rexp (-r * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -r) (by linarith) 0
  have h2 : IntegrableOn (fun t : ℝ => t * rexp (-r * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := r) (by norm_num)
      one_pos hr
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hg : IntegrableOn (fun t : ℝ => (a + b * t) * rexp (-r * t)) (Ioi 0) := by
    have h3 : IntegrableOn (fun t : ℝ => a * rexp (-r * t) + b * (t * rexp (-r * t))) (Ioi 0) :=
      (h1.const_mul a).add (h2.const_mul b)
    refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring
  exact Integrable.mono' hg hφ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))

theorem w445864 {G : ℝ → ℝ} {L : NNReal}
    (hG : LipschitzOnWith L G (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  refine w718789 (a := |G 0|) (b := L) hs ?_ (fun t ht => ?_)
  · have hc : ContinuousOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn (hG.continuousOn.mono Ioi_subset_Ici_self)).mul
        (Continuous.continuousOn (by fun_prop))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |G t| ≤ |G 0| + L * t := by
      have h3 := hG.dist_le_mul t (mem_Ici.mpr (le_of_lt ht)) 0 (mem_Ici.mpr le_rfl)
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht] at h3
      have h4 := abs_sub_abs_le_abs_sub (G t) (G 0)
      linarith
    have h2 : (-s * t).re = -s.re * t := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem w887243 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) = 1 / s := by
  rw [integral_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0]
  simp

theorem w127859 {a : ℝ} {s : ℂ} (hs : 0 < s.re + a) :
    ∫ t in Ioi (0 : ℝ), (rexp (-a * t) : ℂ) * Complex.exp (-s * t) = 1 / (s + a) := by
  have h : ∀ t : ℝ, (rexp (-a * t) : ℂ) * Complex.exp (-s * t) =
      Complex.exp (-(s + a) * t) := by
    intro t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [w887243 (by simp; linarith)]

theorem w488132 {a : ℝ} {s : ℂ} (hs : 0 < s.re + a) :
    IntegrableOn (fun t : ℝ => (rexp (-a * t) : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  have h : (fun t : ℝ => (rexp (-a * t) : ℂ) * Complex.exp (-s * t)) =
      fun t : ℝ => Complex.exp (-(s + a) * t) := by
    funext t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0

end w883580
