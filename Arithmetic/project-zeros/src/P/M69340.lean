module

public import Mathlib

@[expose] public section

namespace w883580.w491361

open Real MeasureTheory Filter Topology Set

noncomputable def w936423 (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), g t * Complex.exp (-s * t)

theorem w022508 {g : ℝ → ℂ} {σ : ℝ}
    (h : IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
  have hc : Continuous (fun t : ℝ => Complex.exp ((σ : ℂ) * t)) := by fun_prop
  refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.mul_apply, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
    mul_one]

theorem w761424 (g : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    ‖g t * Complex.exp (-s * t)‖ = ‖g t * Complex.exp (-(s.re : ℂ) * t)‖ := by
  simp [Complex.norm_exp]

theorem w632911 {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ => g t * Complex.exp (-s * t)) (Ioi 0) := by
  have hm := w022508 (hint s.re hs)
  have hc : Continuous (fun t : ℝ => Complex.exp (-s * t)) := by fun_prop
  exact Integrable.mono (hint s.re hs) (hm.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun t => (w761424 g s t).le)

theorem w461033 {δ t : ℝ} (hδ : 0 < δ) : t * rexp (-δ * t) ≤ 1 / δ := by
  have h := Real.add_one_le_exp (δ * t)
  have e : rexp (-δ * t) * rexp (δ * t) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-δ * t)
  rw [le_div_iff₀ hδ]
  nlinarith [mul_nonneg hE.le (sub_nonneg.2 h)]

theorem w256452 {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => (-(t : ℂ) * g t) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
  intro σ hσ
  have hσ' : σ₀ < (σ₀ + σ) / 2 := by linarith
  have hδ : 0 < σ - (σ₀ + σ) / 2 := by linarith
  have hc : Continuous (fun t : ℝ =>
      -(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)) := by fun_prop
  have hb : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖-(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)‖ ≤
        1 / (σ - (σ₀ + σ) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) ≤ t := le_of_lt (show (0 : ℝ) < t from ht)
    have hn : ‖-(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)‖ =
        t * rexp (-(σ - (σ₀ + σ) / 2) * t) := by
      rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht']
      congr 2
      simp
    rw [hn]
    exact w461033 hδ
  refine ((hint _ hσ').bdd_mul hc.aestronglyMeasurable hb).congr (ae_of_all _ fun t => ?_)
  have he : Complex.exp (-(σ : ℂ) * t) = Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t) *
      Complex.exp (-(((σ₀ + σ) / 2 : ℝ) : ℂ) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only
  rw [he]
  ring

theorem w678769 {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (w936423 g) (w936423 (fun t => -(t : ℂ) * g t) s) s := by
  have hε0 : 0 < (s.re - σ₀) / 2 := by linarith
  have hσ : σ₀ < s.re - (s.re - σ₀) / 2 := by linarith
  have hm := w022508 (hint (σ₀ + 1) (by linarith))
  have hneg : Continuous (fun t : ℝ => -(t : ℂ)) := by fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (t : ℝ) => g t * Complex.exp (-z * t))
    (F' := fun (z : ℂ) (t : ℝ) => (-(t : ℂ) * g t) * Complex.exp (-z * t))
    (bound := fun (t : ℝ) => ‖(-(t : ℂ) * g t) *
      Complex.exp (-((s.re - (s.re - σ₀) / 2 : ℝ) : ℂ) * t)‖)
    (Metric.ball_mem_nhds s hε0)
    (Eventually.of_forall fun z => hm.mul (by fun_prop : Continuous
      (fun t : ℝ => Complex.exp (-z * t))).aestronglyMeasurable)
    (w632911 hint hs)
    ((hneg.aestronglyMeasurable.mul hm).mul
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s * t))).aestronglyMeasurable)
    ?_ (w256452 hint _ hσ).norm ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    have w795422 : s.re - (s.re - σ₀) / 2 < z.re := by
      have h1 : dist z s < (s.re - σ₀) / 2 := hz
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h2
      have h3 := neg_abs_le (z.re - s.re)
      linarith
    rw [norm_mul, norm_mul (-(t : ℂ) * g t), Complex.norm_exp, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [mul_lt_mul_of_pos_right w795422 ht']
  · filter_upwards with t z _
    have h := (((hasDerivAt_neg z).mul_const (t : ℂ)).cexp).const_mul (g t)
    convert h using 1
    ring

theorem w945255 {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    DifferentiableOn ℂ (w936423 g) {s : ℂ | σ₀ < s.re} :=
  fun _ hs => (w678769 hint hs).differentiableAt.differentiableWithinAt

theorem w261724 (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem w682567 (n : ℕ) : ∀ {g : ℝ → ℂ} {σ₀ : ℝ},
    (∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) →
    ∀ {s : ℂ}, σ₀ < s.re →
      iteratedDeriv n (w936423 g) s = w936423 (fun t => (-(t : ℂ)) ^ n * g t) s := by
  induction n with
  | zero => intro g σ₀ _ s _; simp
  | succ n ih =>
    intro g σ₀ hg s hs
    rw [iteratedDeriv_succ']
    have heq : deriv (w936423 g) =ᶠ[𝓝 s] w936423 (fun t => -(t : ℂ) * g t) := by
      filter_upwards [(w261724 σ₀).mem_nhds hs] with z hz
      exact (w678769 hg hz).deriv
    rw [heq.iteratedDeriv_eq n, ih (w256452 hg) hs]
    congr 1
    funext t
    ring

end w883580.w491361
