import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607)

private theorem w770124 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}
    {O O' : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ) (w494166 : IsOpen O') (hsub : O' ⊆ O) :
    U.w166675 O' σ :=
  ⟨w494166, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem w887033 : w045873 := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, w249777, hz₀⟩ := hz
  obtain ⟨S1, -, -, w005260, -⟩ := hL.w793227 n X U hU.1
  obtain ⟨w459039, w367924, w931733, w421781⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (v506607 n)) (σ : v506607 n → Z) (g : G), IsPreconnected B → (U.pull π).w166675 B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ w000881 ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((w367924 B σ hσ).2.1 g)
    have han := ((hL.w519636.w357069 n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ w000881 hζ
  have transfer : ∀ (B B' : Set (v506607 n)) (σ σ' : v506607 n → Z) (ξ : v506607 n), IsPreconnected B →
      (U.pull π).w166675 B σ → (U.pull π).w166675 B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ w474137 heq w579418 g
    obtain ⟨h, hh⟩ := w421781 B σ B' σ' ξ hσ hσ' hξ w474137 heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds w474137] with ζ hζ w626767
    have h0 := w579418 (g * h⁻¹) ζ w626767
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have w667821 : ∀ x ∈ U.Ω, ∃ (B : Set (v506607 n)) (σ : v506607 n → Z), Convex ℝ B ∧ (U.pull π).w166675 B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, w445545⟩ := w931733 z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, w770124 hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [w445545]⟩
  have w305471 : ∀ (B : Set (v506607 n)) (σ : v506607 n → Z) (x : X), x ∈ U.Ω → (U.pull π).w166675 B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB w507174
    have h1 := w005260 B (π ∘ σ) (w367924 B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, w507174] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let w754132 : X → Prop := fun x => ∃ (B : Set (v506607 n)) (σ : v506607 n → Z), Convex ℝ B ∧
    (U.pull π).w166675 B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have w451433 : ∀ (x : X) (B : Set (v506607 n)) (σ : v506607 n → Z), Convex ℝ B → (U.pull π).w166675 B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (w754132 x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB w507174
    constructor
    · rintro ⟨B', σ', -, hσ', hB', w836969, w579418⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (w836969.trans w507174.symm) w579418
    · exact fun h => ⟨B, σ, hBc, hσ, hB, w507174, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (w754132 x' ↔ w754132 x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, w507174⟩ := w667821 x hx
    filter_upwards [w305471 B σ x hx hσ hB w507174] with x' hx'
    rw [w451433 x' B σ hBc hσ hx'.1 hx'.2, w451433 x B σ hBc hσ hB w507174]
  have alive : ∀ x ∈ U.Ω, ¬w754132 x := by
    have hcont : ContinuousOn (fun x => decide (w754132 x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have w378972 : ¬w754132 (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, w507174, w579418⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 w507174.symm).exists
      have h0 := w579418 g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx w249777
    simp [hd, w378972] at h
  obtain ⟨w545084, w315680⟩ : ∃ w545084 : v506607 n, MvPolynomial.eval w545084 U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, w020163, hBc, w013828, w085800⟩ : ∃ B : Set (v506607 n), IsOpen B ∧ Convex ℝ B ∧ w545084 ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) w545084 w315680
    exact ⟨Metric.ball w545084 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := w459039 B w020163 hBc w085800
  have w779278 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 w545084 w013828
    have hp : U.p (π (τ i w545084)) = w545084 := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact w013828, by rw [hp], h⟩
  choose g hg using w779278
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((w367924 B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (v506607 n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV w221249 ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, w713276⟩ := hg i
    exact w713276 (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (w221249 hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.v957260)) (V : Set (v506607 n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV w221249 w536982
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono w221249).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, w374562, w665027⟩ := step a V hV w221249 w536982
      obtain ⟨ξ, ⟨w485426, w443672⟩, w132971⟩ := ih _ hV' (inter_subset_left.trans w221249) ⟨ξ₁, w374562, w665027⟩
      refine ⟨ξ, w485426, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact w443672
      · exact w132971 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨w555983, hξ⟩
    have hB := w020163.mem_nhds w555983
    have w000881 : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 w000881] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B w020163 subset_rfl ⟨w545084, w013828⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨w555983, hξ⟩
    refine ⟨w085800 ξ w555983, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ w555983).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end w439130.w705092.Order
