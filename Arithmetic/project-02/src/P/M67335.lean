import P.M50856

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v746865

variable {X : Type} {n : ℕ}

private theorem w456414 [TopologicalSpace X] {U : w166840 X n} {f : X → ℂ} (hf : U.w750543 f) : U.w750543 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem w078437 (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have w181343 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [w181343]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have w181343 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [w181343]
    exact isCompact_singleton

theorem w370473 : w027061 := by
  classical
  intro w727006 n X _ U φ G A C hU hφ hG hA w217363 x₀ hx₀
  obtain ⟨w123348, w232086⟩ := hx₀
  set W := Submodule.span ℂ (U.v832321 φ)
  have w093900 : (W : Set (X → ℂ)) = U.v832321 φ := (w727006.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((w727006.w329465 n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.w750543 f → ContinuousOn f U.Ω := (w727006.w793227 n X U hU).2.2.2.2.2.1
  choose! f hfhol w600956 hfG using w217363
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have w102697 : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨w456414 (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact w600956 x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 w232086
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have w598513 : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have w960908 : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, w333139, hg⟩ := (w078437 U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact w598513.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact w600956 x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have w198414 : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (w598513.mono w102697)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, w102697 x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, w198414⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (w598513.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have w354342 : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, w198414⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have w521748 : (b i : X → ℂ) ∈ U.v832321 φ := w093900 ▸ (b i).2
        exact ((hcont _ w521748.1) x₀ w123348).tendsto.mono_left w960908
    rw [show g x₀ = _ from w354342 ⟨g, w198414⟩ x₀]
    exact hsum.congr fun x => (w354342 _ _).symm
  refine ⟨g, (show g ∈ U.v832321 φ from w093900 ▸ w198414).1, fun x hx => (w333139 x).1 hx, ?_⟩
  have w112793 : Tendsto G u (𝓝 (G x₀)) := (hG x₀ w123348).tendsto.mono_left w960908
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto w112793 hsq (w598513.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end w439130.w705092.v746865
