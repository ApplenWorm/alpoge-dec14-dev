module

public import P.M76666

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem w108210
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t) =
      w181287 h R s / s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hw : 1 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [w763139 hs, w985598 (R := R) hsum hw, w181287,
    add_sub_cancel_right]
  field_simp
  ring

theorem w306489
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {σ : ℝ} (hσ : 0 < σ) : (w181287 h R σ).im = 0 := by
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hs0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have heq := w108210 (R := R) hsum hσ'
  have hA : w181287 h R σ =
      σ * ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-(σ : ℂ) * t) := by
    rw [heq]
    field_simp
  have hint : ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((∫ t in Ioi (0 : ℝ), w254366 t * rexp (-σ * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext t
    push_cast
    ring_nf
  rw [hA, hint]
  simp

theorem w130904 {f : ℂ → ℂ} {a b : ℂ} (ha : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ f b) :
    AnalyticAt ℂ (dslope f a) b := by
  by_cases hab : b = a
  · subst hab
    obtain ⟨p, hp⟩ := ha
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have w000881 : (fun z : ℂ => (z - a)⁻¹ * (f z - f a)) =ᶠ[𝓝 b] dslope f a := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hab] with z hz
      have hz' : z ≠ a := hz
      rw [dslope_of_ne _ hz', slope_def_module, smul_eq_mul]
    refine AnalyticAt.congr ?_ w000881
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hab)).mul
      (hb.sub analyticAt_const)

theorem w749467 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    (w181287 h R 0).im = 0 := by
  have hz : riemannZeta (0 + 1) ≠ 0 := by
    rw [zero_add]
    exact riemannZeta_ne_zero_of_one_le_re (by simp)
  have hA : ContinuousAt (w181287 h R) 0 :=
    (w696996 hh hR hR' (by norm_num) hz).continuousAt
  have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have ht : Tendsto (fun σ : ℝ => (w181287 h R σ).im) (𝓝[>] 0)
      (𝓝 (w181287 h R 0).im) :=
    (Complex.continuous_im.tendsto _).comp (hA.tendsto.comp h1)
  have h0 : Tendsto (fun σ : ℝ => (w181287 h R σ).im) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ =>
      (w306489 (R := R) hsum hσ).symm)
  exact tendsto_nhds_unique ht h0

end w883580
