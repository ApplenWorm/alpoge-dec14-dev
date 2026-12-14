import P.M20449
import P.M56554

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185

theorem w341479 : v285448 → w875126 → w012103 := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x w499379 hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (w996800 w' (c' i)) z ∧
      v034485 (w225892 (μ ∘ π) (c' i) z) = v034485 (fderiv ℝ (w996800 w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, v024928 k (f' ∘ (c' i).symm) (c x) = ∑ j, w996800 w' (c' i) (c x) j * w646849 Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 w499379) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have w951878 : w996800 (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, w996800 w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, w996800 w' (c' i) z = w255332 c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change w255332 c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [w759631.v892529 hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have w772004 : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [w759631.v892529 hz.2 f']
    rfl
  have mF := w759631.v463997 _ w772004 fun i => (H i).2.1
  refine ⟨⟨w499379, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, w951878.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := w759631.v463997 _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine w759631.w885214 hc.w258717.1 (w473444 n) _ _ fun i => ?_
    obtain ⟨-, u1, w780697, w991243⟩ := U i z (hz.1 i)
    have e : w225892 (μ ∘ π) (c' i) z = w225892 μ c z := by
      simp only [w225892, Function.comp_apply, u1, w780697, w991243]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [v024928, mF.2, w951878.self_of_nhds]
    refine w759631.w743625 _ _ _ _ _ (fun j => w646849 Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, w780697, -⟩ := U i _ (t0 i)
    have e : w646849 Y.g (c' i) (c x) = w646849 Z.g c (c x) := by
      rw [w646849, w646849, hc.g, u1, w780697]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end w675311.w776185
