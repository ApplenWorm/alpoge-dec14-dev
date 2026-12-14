module

public import P.M79093

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem w648017 {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem w993382 {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem w388265 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := w648017 hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem w163498 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := w648017 hs
  exact ((w216163 h1).sub (w216163 h2)).add
    (w216163 h3)

theorem w757077 {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := w648017 hs
  exact ((w216163 h1).sub (w216163 h2)).add
    (w216163 h3)

theorem w904647
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2) (w777486 : w598519 δ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {s : ℂ | -δ < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → w181287 h R s = B s := by
  obtain ⟨L, hL⟩ := w817822
  have w970366 := w232808 hh hR hR' hsum
  have hlim := w882704 hh hR hR' hsum
  have w671926 : AnalyticAt ℂ (w181287 h R) 0 :=
    w603115 hh hR hR' (by simp)
  set A := w181287 h R with hA
  set c := (A 0).re with hc
  obtain ⟨w164282, w147088⟩ := w962179 (a := ![12, -24, 12]) w107406 hL
  have w683911 : LipschitzOnWith w164282 w630800 (Ici 0) := w147088
  have w875488 : Tendsto w630800 atTop (𝓝 (4 * c)) := by
    have h1 := w413231 (a := ![12, -24, 12]) w107406 hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := w335584 (by linarith) w777486
  obtain ⟨C', hC'⟩ := w001227 hδ (Real.log_pos one_lt_two) w875488 hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => w630800 t - 4 * c + C' * rexp (-δ * t) with hf
  set w475032 : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t)
    with w706330
  set P : ℂ → ℂ := fun s => 12 * w475032 1 / (1 - s) - 24 * w475032 2 / (2 - s) + 12 * w475032 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have w990265 : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((w630800 t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have w374571 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (w630800 t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨w445864 w683911 hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (w488132 hsδ).const_mul _⟩
  have w228820 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, w264240, w869122⟩ := w374571 s hs
    rw [w990265]
    exact (hi1.sub w264240).add w869122
  have w967682 : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, w264240, w869122⟩ := w374571 s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have w973588 : s + δ ≠ 0 := w993382 (by linarith)
    obtain ⟨h1, h2, h3⟩ := w648017 hs1
    have hi12 : IntegrableOn (fun t : ℝ => (w630800 t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub w264240
    rw [w990265, integral_add hi12 w869122, integral_sub hi1 w264240, integral_const_mul,
      integral_const_mul, w537859 hL hs hs1, w887243 hs,
      w127859 hsδ, w108210 (R := R) hsum hs]
    simp only [hF, hP, hq, w706330]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← w970366]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have w428581 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (w228820 σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have w104645 : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have w795422 : (σ : ℂ).re < 1 := by simpa using hσ1
    have w117268 : AnalyticAt ℂ A σ := w696996 hh hR hR'
      (by simpa using hσ2) (w849211 hσ2)
    have w713276 : (σ : ℂ) + δ ≠ 0 := w993382 (by simpa using hσ)
    rw [hF]
    exact ((((w163498 w795422).mul (w130904 w671926 w117268)).add
      (analyticAt_const.mul (w388265 w795422))).sub
      (w757077 w795422)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) w713276)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have w531587 := w785026 (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos w428581 w104645
    (fun σ hσ hσ1 => (w967682 σ (by simpa using hσ) (by simpa using hσ1)).symm)
  have hE := w218206 (f := fun t => (f t : ℂ)) (σ₀ := -δ) (fun σ hσ =>
    IntegrableOn.congr_fun (Integrable.ofReal (w531587 σ hσ)) (fun t _ => (hcast σ t).symm)
      measurableSet_Ioi)
  refine ⟨fun s => (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
    ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ)),
    fun s hs => ?_, fun s hs hs1 => ?_⟩
  · have hs1 : s.re < 1 := hs.2
    have w713276 : s + δ ≠ 0 := w993382 hs.1
    have w724196 : AnalyticAt ℂ (fun z : ℂ => z * ((1 - z) * (2 - z) * (3 - z) / 24)) s := by
      fun_prop
    have hq' : AnalyticAt ℂ q s := by
      rw [hq]
      exact w388265 hs1
    have hP' : AnalyticAt ℂ P s := by
      rw [hP]
      exact w757077 hs1
    exact analyticAt_const.add (w724196.mul ((((hE s hs.1).sub (analyticAt_const.mul hq')).add
      hP').sub (analyticAt_const.div (analyticAt_id.add analyticAt_const) w713276)))
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨h1, h2, h3⟩ := w648017 hs1
    have w973588 : s + δ ≠ 0 := w993382 (by linarith)
    show A s = (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
      ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ))
    rw [w967682 s hs hs1, hF]
    simp only
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← w970366]
    field_simp
    ring

end w883580
