import P.M78941

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w905724
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : w166840 X n} {J f : X → ℂ} {φ : X → ℝ}

theorem w001397.w884202 (sh : w742713) (rem : w879523) (h : w001397 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.v832321 φ) : ∃ g ∈ Y.v832321 φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.w532207 sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.v442461) ((c₂ x hx).mono h.v442461)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem w001397.w070853 (sh : w742713) (w845128 : w145061) (rem : w879523) (h : w001397 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.v832321 φ) = dim (Y.v832321 φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine w360679 (Z.Ω.indicator 1) ((w845128 n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨w811651 (h.w499379 hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.v442461 hx)⟩
  · obtain ⟨g, hg, e⟩ := h.w884202 sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.v500185 sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end w439130.w705092.v776857.w905724
