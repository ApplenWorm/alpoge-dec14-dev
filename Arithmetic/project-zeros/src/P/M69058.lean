module

public import P.M84533
public import P.M43013

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w009700 {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2)
    (h : w598519 δ) : ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨g, hg, hsum⟩ := w565709
  obtain ⟨R, hR, hR'⟩ := w827226
  obtain ⟨B, hB, hAB⟩ :=
    w904647 hg hR hR' hsum hδ w472162 h
  intro ρ hρ hz
  have hζ : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_compl_singleton
  set V : ℂ → ℂ := fun w => w ^ 2 * B (w - 1) + w + 1 + 1 / (w - 1) + g w with hV
  have key : ∀ w : ℂ, 1 < w.re → w.re < 2 → deriv riemannZeta w = -(V w * riemannZeta w) := by
    intro w hw w503105
    have hw1 : w ≠ 1 := by
      rintro rfl
      norm_num at hw
    have hw0 : w ^ 2 ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      rw [h0] at hw
      norm_num at hw
    have h1 := hAB (w - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    simp only [w181287, w222583, sub_add_cancel, hw1, ↓reduceIte] at h1
    rw [div_eq_iff hw0] at h1
    have h2 : -deriv riemannZeta w / riemannZeta w = V w := by
      simp only [hV]
      linear_combination h1
    rw [← h2]
    field_simp [riemannZeta_ne_zero_of_one_lt_re hw]
  have w184002 : ∀ w : ℂ, 1 - δ < w.re → w.re < 2 → w ≠ 1 → AnalyticAt ℂ V w := by
    intro w w795422 w584730 hw1
    have w573568 : AnalyticAt ℂ (fun z : ℂ => B (z - 1)) w :=
      AnalyticAt.comp (g := B) (f := fun z : ℂ => z - 1) (x := w)
        (hB (w - 1) ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith,
          by simp only [Complex.sub_re, Complex.one_re]; linarith⟩)
        (analyticAt_id.sub analyticAt_const)
    have w731111 : AnalyticAt ℂ g w := hg w (by simp only [Set.mem_ofPred_eq]; linarith)
    exact (((((analyticAt_id.pow 2).mul w573568).add analyticAt_id).add analyticAt_const).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))).add w731111
  have w869464 : ∀ U : Set ℂ, Convex ℝ U → IsOpen U →
      (∀ w ∈ U, 1 - δ < w.re ∧ w.re < 2 ∧ w ≠ 1) →
      ∀ z₀ ∈ U, 1 < z₀.re → ρ ∈ U → False := by
    intro U hUc hUo hU z₀ w695955 hz₀ w332669
    have hpre := hUc.isPreconnected
    have w080711 : z₀.re < 2 := (hU z₀ w695955).2.1
    have heq : Set.EqOn (deriv riemannZeta) (fun w => -(V w * riemannZeta w)) U :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hζ.deriv.mono fun w hw => (hU w hw).2.2)
        (fun w hw => ((w184002 w (hU w hw).1 (hU w hw).2.1 (hU w hw).2.2).mul
          (hζ w (hU w hw).2.2)).neg)
        hpre w695955
        (by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀,
            (isOpen_lt Complex.continuous_re continuous_const).mem_nhds w080711]
            with w hw w503105 using key w hw w503105)
    have w908484 : ∀ᶠ w in 𝓝 ρ, deriv riemannZeta w = -(V w * riemannZeta w) :=
      Filter.eventually_of_mem (hUo.mem_nhds w332669) fun w hw => heq hw
    have hloc := w451543 (hζ ρ (hU ρ w332669).2.2)
      (w184002 ρ (hU ρ w332669).1 (hU ρ w332669).2.1 (hU ρ w332669).2.2).continuousAt hz w908484
    have w579418 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (hζ.mono fun w hw => (hU w hw).2.2) hpre w332669 hloc
    exact riemannZeta_ne_zero_of_one_lt_re hz₀ (w579418 w695955)
  by_cases w640889 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re w640889 hz
  rw [not_le] at w640889
  have hopen : IsOpen ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hconv : Convex ℝ ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  rcases lt_trichotomy ρ.im 0 with w588651 | w588651 | w588651
  · refine w869464 (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | w.im < 0})
      (hconv.inter (convex_halfSpace_im_lt _))
      (hopen.inter (isOpen_lt Complex.continuous_im continuous_const))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 - Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, w588651⟩
  · have hρr : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [w588651])
    rw [hρr] at hz
    exact w867986 (by linarith) w640889 hz
  · refine w869464 (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | 0 < w.im})
      (hconv.inter (convex_halfSpace_im_gt _))
      (hopen.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 + Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, w588651⟩

end w883580
