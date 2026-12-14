import P.M96740
import P.M08882

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w823593

theorem w302560 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ} (ha : w253765 σ φ a) (hb : w253765 σ φ b) :
    a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra w713276
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 w713276)
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  have w463900 := (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hsq)).const_mul_atTop hpos
  obtain ⟨s, h₁, h₂, h₃⟩ := (hc.and (hc'.and (w463900.eventually_gt_atTop (c + c')))).exists
  simp only [Function.comp, ← abs_mul] at h₃
  rw [abs_le] at h₁ h₂
  have : |(a - b) * Real.log (‖s‖ ^ 2)| ≤ c + c' := abs_le.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
  exact absurd h₃ (not_lt.2 this)

theorem w956569 (roots : w601198) (frame : w540610) (edges : w548008) (pull : w014785)
    (good : w453243) (mono : w491452) (one : w250992) : w279173 := by
  intro n k d X _ U y ψ θ hk w453312 hU hy hg hm
  rcases U.Ω.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine one n k d X U y ψ θ hk w453312 hU hy hg fun σ hσ => ?_
    obtain ⟨s, -, hs⟩ := hσ.1.exists
    simp [h0] at hs
  obtain ⟨R⟩ := roots (d + 2)
  obtain ⟨S⟩ := frame k (d + 2) hk
  choose ε hε using fun u => edges k d R S u hk
  let Q : w032377 k (d + 2) := ⟨R, S, ε, hε, hk, w453312⟩
  let y' : X → w767388 k (d + 2) := fun x => ⟨y x, hg x⟩
  have hy' : Continuous y' := hy.subtype_mk _
  obtain ⟨A, Ω, hu, hr⟩ := good k d Q (y' x₀) ⟨0, hk⟩
  have hsub : U.Ω ⊆ y' ⁻¹' Ω := hU.subset_isClopen (hr.1.preimage hy') ⟨x₀, hx₀, hu⟩
  obtain ⟨A', hA'⟩ := pull _ X A y' hy'
  have key := fun σ (hσ : U.w650034 σ) N e u => mono k d Q A Ω _ hr (y' ∘ σ) N e u
    (hσ.1.mono fun s hs => ⟨hy'.continuousAt.comp hs.1, hsub hs.2⟩)
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => (hA' σ).2 _ ?_⟩
  · obtain ⟨N, e, u, h₁, h₂, h₃, -⟩ := (hm σ hσ).1
    rw [w302560 ha h₃]
    exact (hA' σ).1 _ (key σ hσ N e u h₁ h₂).1
  · by_cases h : a = 0
    · obtain ⟨N, u, h₁, h₂, h₃⟩ := (hm σ hσ).2 (h ▸ ha)
      simpa only [h, h₃, and_self] using (key σ hσ N 0 u h₁ h₂).2
    · obtain ⟨N, e, u, h₁, h₂, -, h₄⟩ := (hm σ hσ).1
      have h' : ¬(e = 0 ∧ (u 0).v645707) := fun h' => h (w302560 ha (h₄ h'.1 h'.2))
      simpa only [h, h'] using (key σ hσ N e u h₁ h₂).2

end w439130.w705092.w823593
