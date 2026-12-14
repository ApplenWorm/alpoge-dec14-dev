import P.M95312
import P.M31247

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w995386

variable {n : ℕ} {O : Set (v506607 n)} {h f : v506607 n → ℂ}

theorem w490003 (hk : w772194.w316825) (hO : IsOpen O) (hh : DifferentiableOn ℂ h O)
    (hf : DifferentiableOn ℂ f {z ∈ O | h z ≠ 0}) (hint : ∫⁻ z in {z ∈ O | h z ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) {ξ : v506607 n}
    (hξ : ξ ∈ O) (w713276 : ∃ᶠ z in 𝓝 ξ, h z ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ g, DifferentiableOn ℂ g (ball ξ ρ) ∧ EqOn g f (ball ξ ρ ∩ {z ∈ O | h z ≠ 0}) := by
  classical
  obtain ⟨v, ρ, hρ, w573381⟩ := w588905 hO hh hξ w713276
  set S : Set (v506607 n) := {z ∈ O | h z ≠ 0} with w677583
  have hS : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hg := w861648 hk hS hf (ξ := ξ) (v := v) (ρ := ρ) fun z hz t ht =>
    ⟨(w573381 z hz).1 t (sphere_subset_ball one_lt_two ht), (w573381 z hz).2 t ht⟩
  refine ⟨ρ, hρ, _, hg, ?_⟩
  have hF : Measurable (S.piecewise f 0) :=
    hf.continuousOn.measurable_piecewise continuousOn_const hS.measurableSet
  have hG : Measurable fun z => ‖S.piecewise f 0 z‖ₑ ^ 2 := hF.enorm.pow_const 2
  have hfin : ∫⁻ z, ‖S.piecewise f 0 z‖ₑ ^ 2 < ⊤ := by
    rw [← lintegral_indicator hS.measurableSet] at hint
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hint
    by_cases hz : z ∈ S <;> simp [hz]
  have hU : IsOpen (ball ξ ρ ∩ S) := isOpen_ball.inter hS
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU (hg.continuousOn.mono inter_subset_left)
    (hf.continuousOn.mono inter_subset_right)
  filter_upwards [ae_restrict_mem hU.measurableSet,
    ae_restrict_of_ae (w809097 hG hfin v 2)] with z hz hz'
  have w525928 := w573381 z (ball_subset_closedBall hz.1)
  have hη : DifferentiableOn ℂ (fun t : ℂ => h (z + t • v)) (ball 0 2) := hh.comp (by fun_prop) w525928.1
  have hT : IsOpen {t ∈ ball (0 : ℂ) 2 | h (z + t • v) ≠ 0} :=
    hη.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  have := v013268 hk (φ := fun t : ℂ => f (z + t • v)) hη w525928.2 (by simpa using hz.2.2)
    (hf.comp (by fun_prop) fun t ht => ⟨w525928.1 t ht.1, ht.2⟩) (by
      refine lt_of_le_of_lt ?_ hz'
      refine le_trans (setLIntegral_congr_fun hT.measurableSet fun t ht => ?_).le
        (lintegral_mono_set fun t ht => ht.1)
      rw [piecewise_eq_of_mem S f 0 ⟨w525928.1 t ht.1, ht.2⟩])
  simpa using this

theorem w958386 {S : Set (v506607 n)} (hO : IsOpen O) (hS : S ⊆ O) (hd : O ⊆ closure S)
    (hl : ∀ ξ ∈ O, ∃ ρ > (0 : ℝ), ∃ g, DifferentiableOn ℂ g (ball ξ ρ) ∧ EqOn g f (ball ξ ρ ∩ S)) :
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f S := by
  choose! ρ hρ g hg hgf using hl
  have key : ∀ ξ ∈ O, ∀ ζ ∈ O ∩ ball ξ (ρ ξ), limUnder (𝓝[S] ζ) f = g ξ ζ := by
    intro ξ hξ ζ hζ
    have := mem_closure_iff_nhdsWithin_neBot.1 (hd hζ.1)
    have hb := isOpen_ball.mem_nhds hζ.2
    refine Tendsto.limUnder_eq
      ((((hg ξ hξ).continuousOn.continuousAt hb).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with z h1 h2 using hgf ξ hξ ⟨h1, h2⟩
  refine ⟨fun ζ => limUnder (𝓝[S] ζ) f, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · refine (((hg ξ hξ).differentiableAt (ball_mem_nhds ξ (hρ ξ hξ))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO.mem_nhds hξ, ball_mem_nhds ξ (hρ ξ hξ)] with ζ h1 h2 using key ξ hξ ζ ⟨h1, h2⟩
  · have hm := mem_ball_self (x := ξ) (hρ ξ (hS hξ))
    exact (key ξ (hS hξ) ξ ⟨hS hξ, hm⟩).trans (hgf ξ (hS hξ) ⟨hm, hξ⟩)

end w995386

theorem w165519 : w170530 := by
  intro hk n O h f hO hh hd hf hint
  refine w995386.w958386 hO (fun z hz => hz.1) hd fun ξ hξ => ?_
  obtain ⟨r, hr, hfin⟩ := hint ξ hξ
  have he : {z ∈ ball ξ r ∩ O | h z ≠ 0} = ball ξ r ∩ {z ∈ O | h z ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]
  obtain ⟨ρ, hρ, g, hg, hgf⟩ := w995386.w490003 hk.w357069 (isOpen_ball.inter hO)
    (hh.mono inter_subset_right) (f := f) (he ▸ hf.mono inter_subset_right) (he ▸ hfin) ⟨mem_ball_self hr, hξ⟩
    ((mem_closure_iff_frequently.1 (hd hξ)).mono fun z hz => hz.2)
  refine ⟨min ρ r, lt_min hρ hr, g, hg.mono (ball_subset_ball (min_le_left _ _)), fun z hz => hgf ?_⟩
  exact ⟨ball_subset_ball (min_le_left _ _) hz.1, ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2.1⟩, hz.2.2⟩

end w439130.w705092.v776857
