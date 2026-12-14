module

public import P.M28431
public import P.M69285

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

noncomputable def w222583 (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def w181287 (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (w222583 h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem w165620 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (w795422 : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (w222583 h R) w := by
  have w000881 : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] w222583 h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z w922698
    have w050641 : z ≠ 1 := w922698
    simp only [w222583, w050641, ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ w000881
  have h1 := w437925 hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w w795422)

theorem w619990 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (w222583 h R) 1 := by
  have w000881 : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] w222583 h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have w121965 : w ≠ 1 := hw1
      simp only [w222583, w121965, ↓reduceIte]
      rw [hw]
      ring
    · simp [w222583]
  exact (hR.sub (hh 1 (by norm_num))).congr w000881

theorem w695165 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (w795422 : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (w222583 h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact w619990 hh hR hR'
  · exact w165620 hh hw1 w795422 hz

theorem w985598
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + w222583 h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [w222583, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem w696996 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (w795422 : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (w181287 h R) s := by
  have w048289 : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => w222583 h R (z + 1)) s :=
    AnalyticAt.comp (g := w222583 h R) (f := fun z : ℂ => z + 1) (x := s)
      (w695165 hh hR hR' w048289 hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end w883580
