import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593.w361294

variable {k d : ℕ}

theorem w728820 (hP : w734492) (hk : 0 < k) (u : w209440 k d) {T₀ y₀ : ℂ}
    (hs : (u.F T₀).Separable) (hr : (u.F T₀).IsRoot y₀) :
    ∃ g : ℂ → ℂ, ∃ ε > 0, ContinuousOn g (ball T₀ ε) ∧ g T₀ = y₀ ∧
      (∀ T ∈ ball T₀ ε, (u.F T).IsRoot (g T)) ∧
      ∀ᶠ z in 𝓝 (T₀, y₀), (u.F z.1).IsRoot z.2 → z.2 = g z.1 := by
  classical
  obtain ⟨hcov, -⟩ := hP k d hk
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hcov (u, T₀) hs
  let e₀ : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u, T₀), y₀), hr⟩
  have he₀ : e₀ ∈ (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hxU
  set i₁ := (H ⟨e₀, he₀⟩).2 with hi₁
  set V : Set ℂ := {T | (u, T) ∈ U} with w794312
  have hV : IsOpen V := hU.preimage (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨ε, hε, w090470⟩ := Metric.isOpen_iff.mp hV T₀ hxU
  let sec : ℂ → {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := fun T =>
    if hT : (u, T) ∈ U then (H.symm (⟨(u, T), hT⟩, i₁)).1 else e₀
  have w114966 : ∀ T (hT : (u, T) ∈ U), sec T = (H.symm (⟨(u, T), hT⟩, i₁)).1 := fun T hT => by simp [sec, hT]
  have w351510 : ∀ T, (u, T) ∈ U → (sec T).1.1 = (u, T) := by
    intro T hT
    rw [w114966 T hT]
    have := hH (H.symm (⟨(u, T), hT⟩, i₁))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have w436934 : H.symm (⟨(u, T₀), hxU⟩, i₁) = ⟨e₀, he₀⟩ := by
    apply H.injective
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (hH ⟨e₀, he₀⟩).symm
  refine ⟨fun T => (sec T).1.2, ε, hε, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun T => (sec T).1.2) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : V.domRestrict (fun T => (sec T).1.2) =
          fun T : V => ((H.symm (⟨(u, T.1), T.2⟩, i₁)).1).1.2 := by
        funext T
        simp only [Set.domRestrict_apply]
        rw [w114966 T.1 T.2]
      rw [this]
      fun_prop
    exact hc.mono w090470
  · show (sec T₀).1.2 = y₀
    rw [w114966 T₀ hxU, w436934]
  · intro T hT
    have h1 := (sec T).2
    rw [w351510 T (w090470 hT)] at h1
    exact h1
  · set W : Set ((fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U) :=
      {e | (H e).2 = i₁} with w347598
    have hW : IsOpen W := (isOpen_discrete {i₁}).preimage (continuous_snd.comp H.continuous)
    have hW' : IsOpen (Subtype.val '' W) := hpU.isOpenMap_subtype_val W hW
    obtain ⟨N, hN, w493987⟩ := isOpen_induced_iff.mp hW'
    have w414089 : e₀ ∈ Subtype.val '' W := ⟨⟨e₀, he₀⟩, rfl, rfl⟩
    have hN₀ : ((u, T₀), y₀) ∈ N := by
      rw [← w493987] at w414089
      exact w414089
    have hφ : Continuous fun z : ℂ × ℂ => ((u, z.1), z.2) := by fun_prop
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (hN.mem_nhds hN₀)] with z hz w432456
    have hz' : (⟨((u, z.1), z.2), w432456⟩ : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2})
        ∈ Subtype.val '' W := by
      rw [← w493987]
      exact hz
    obtain ⟨e', w939756, w681963⟩ := hz'
    have hU' : (u, z.1) ∈ U := by
      have := e'.2
      simp only [Set.mem_preimage] at this
      rw [w681963] at this
      exact this
    have w169757 : H e' = (⟨(u, z.1), hU'⟩, i₁) := by
      refine Prod.ext (Subtype.ext ?_) w939756
      rw [hH e', w681963]
    have : sec z.1 = ⟨((u, z.1), z.2), w432456⟩ := by
      rw [w114966 z.1 hU', ← w169757, Homeomorph.symm_apply_apply, w681963]
    show z.2 = (sec z.1).1.2
    rw [this]

theorem w777113 (hP : w734492) (hk : 0 < k) (u : w209440 k d) {P : Set ℂ}
    (hPc : IsPreconnected P) (hreg : ∀ T ∈ P, (u.F T).Separable) {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ P) (h₂ : ContinuousOn g₂ P) (r₁ : ∀ T ∈ P, (u.F T).IsRoot (g₁ T))
    (r₂ : ∀ T ∈ P, (u.F T).IsRoot (g₂ T)) {T₀ : ℂ} (hT₀ : T₀ ∈ P) (he : g₁ T₀ = g₂ T₀) :
    EqOn g₁ g₂ P := by
  classical
  have key : ∀ T ∈ P, ∀ᶠ T' in 𝓝[P] T, (g₁ T' = g₂ T' ↔ g₁ T = g₂ T) := by
    intro T hT
    by_cases he : g₁ T = g₂ T
    · obtain ⟨g, ε, -, -, -, -, hg⟩ := w728820 hP hk u (hreg T hT) (r₁ T hT)
      have c₁ : Tendsto (fun T' => (T', g₁ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) :=
        (continuousWithinAt_id.prodMk (h₁ T hT)).tendsto
      have c₂ : Tendsto (fun T' => (T', g₂ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) := by
        rw [he]
        exact (continuousWithinAt_id.prodMk (h₂ T hT)).tendsto
      filter_upwards [c₁.eventually hg, c₂.eventually hg, self_mem_nhdsWithin] with T' e₁ e₂ hT'
      simp only [he, iff_true]
      rw [e₁ (r₁ T' hT'), e₂ (r₂ T' hT')]
    · have w713276 : ∀ᶠ T' in 𝓝[P] T, g₁ T' ≠ g₂ T' :=
        ((h₁ T hT).prodMk (h₂ T hT)).tendsto.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
      filter_upwards [w713276] with T' hT'
      simp only [hT', he]
  have hf : ContinuousOn (fun T => decide (g₁ T = g₂ T)) P := by
    intro T hT
    unfold ContinuousWithinAt
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [key T hT] with T' hT'
    exact decide_eq_decide.mpr hT'
  intro T hT
  have := hPc.constant hf hT hT₀
  simpa [he] using this

end w439130.w705092.w823593.w361294
