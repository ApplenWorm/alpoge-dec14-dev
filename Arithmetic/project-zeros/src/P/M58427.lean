module

public import P.M99335
public import P.M12278
public import P.M19752

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem w603115 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (w181287 h R) s :=
  w696996 hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem w232808 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((w181287 h R 0).re : ℂ) = w181287 h R 0 :=
  Complex.ext (by simp) (by simp [w749467 hh hR hR' hsum])

theorem w719366 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L w254366 (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (w181287 h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((w254366 t - (w181287 h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := w445864 hL hs
  have w264240 : IntegrableOn (fun t : ℝ => (((w181287 h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have w990265 : (fun t : ℝ => ((w254366 t - (w181287 h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (w254366 t : ℂ) * Complex.exp (-s * t) -
      (((w181287 h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [w990265, integral_sub hi1 w264240, integral_const_mul, w108210 hsum hs,
    w887243 hs, w232808 hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem w882704 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto w254366 atTop (𝓝 (w181287 h R 0).re) := by
  obtain ⟨L, hL⟩ := w817822
  have hG : LipschitzOnWith L (fun t => w254366 t - (w181287 h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (w181287 h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (w130904 (w603115 hh hR hR' (by simp))
      (w603115 hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := w295642 hG hF
    (fun s hs => w719366 hh hR hR' hsum hL hs)
  simpa using ht.add_const (w181287 h R 0).re

end w883580
