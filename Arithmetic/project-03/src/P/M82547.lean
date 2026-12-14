import Mathlib

namespace w439130.v447140.v204334

open Filter Topology

theorem w916878 {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {x₀ : ℝ}
    (hμ : ContinuousAt μ x₀) (hP : ContinuousAt (Function.uncurry P) (x₀, 0))
    (hP0 : P x₀ 0 ≠ 0) (w432456 : ∀ᶠ x in 𝓝 x₀, μ x = 0 ∨ P x (μ x) = 0) (h0 : μ x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀, μ x = 0 := by
  have h1 : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Function.uncurry P q ≠ 0 := hP.eventually_ne hP0
  have h2 : ContinuousAt (fun x => (x, μ x)) x₀ := continuousAt_id.prodMk hμ
  have h3 : Tendsto (fun x => (x, μ x)) (𝓝 x₀) (𝓝 (x₀, 0)) := by
    simpa [h0] using h2.tendsto
  filter_upwards [h3.eventually h1, w432456] with x hx hr
  exact hr.resolve_right hx

theorem w673473 {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {X : ℝ}
    (hμ : ContinuousOn μ (Set.Ioi X))
    (hP : ∀ x, X < x → ContinuousAt (Function.uncurry P) (x, 0))
    (hP0 : ∀ x, X < x → P x 0 ≠ 0) (w432456 : ∀ x, X < x → μ x = 0 ∨ P x (μ x) = 0)
    (w000881 : ∀ᶠ x in atTop, 0 ≤ μ x) {x : ℝ} (hx : X < x) : 0 ≤ μ x := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 w000881
  set b := max b₀ x with w749989
  have hxb : x ≤ b := le_max_right _ _
  set S : Set ℝ := Set.Icc x b ∩ μ ⁻¹' Set.Ici 0 with w457018
  have hsub : Set.Icc x b ⊆ Set.Ioi X := fun y hy => lt_of_lt_of_le hx hy.1
  have hS_closed : IsClosed S :=
    (hμ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have w418262 : b ∈ S := ⟨⟨hxb, le_rfl⟩, hb₀ b (le_max_left _ _)⟩
  have hbdd : BddBelow S := ⟨x, fun y hy => hy.1.1⟩
  have hz : sInf S ∈ S := hS_closed.csInf_mem ⟨b, w418262⟩ hbdd
  set z := sInf S with w287964
  have hxz : x < z := by
    rcases hz.1.1.eq_or_lt with h | h
    · exfalso
      have : 0 ≤ μ z := hz.2
      rw [← h] at this
      linarith
    · exact h
  have hlt : ∀ y, x ≤ y → y < z → μ y < 0 := by
    intro y hxy hyz
    by_contra hy
    push_neg at hy
    have hyS : y ∈ S := ⟨⟨hxy, hyz.le.trans hz.1.2⟩, hy⟩
    exact absurd (csInf_le hbdd hyS) (not_le.2 hyz)
  have w861617 : X < z := hx.trans hxz
  have hnhds : Set.Ioi X ∈ 𝓝 z := isOpen_Ioi.mem_nhds w861617
  have w661051 : ContinuousAt μ z := hμ.continuousAt hnhds
  have w752278 : ∀ᶠ y in 𝓝 z, 0 ≤ μ y := by
    rcases (show (0 : ℝ) ≤ μ z from hz.2).eq_or_lt with h | h
    · have hr : ∀ᶠ y in 𝓝 z, μ y = 0 ∨ P y (μ y) = 0 := by
        filter_upwards [hnhds] with y hy
        exact w432456 y hy
      filter_upwards [w916878 w661051 (hP z w861617) (hP0 z w861617) hr h.symm] with y hy
      exact hy.ge
    · filter_upwards [w661051.eventually (lt_mem_nhds h)] with y hy
      exact hy.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 w752278
  set y := max x (z - ε / 2) with w964859
  have hxy : x ≤ y := le_max_left _ _
  have hyz : y < z := max_lt hxz (by linarith)
  have hdist : dist y z < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · have : z - ε / 2 ≤ y := le_max_right _ _
      linarith
  exact absurd (hball hdist) (not_le.2 (hlt y hxy hyz))

end w439130.v447140.v204334
