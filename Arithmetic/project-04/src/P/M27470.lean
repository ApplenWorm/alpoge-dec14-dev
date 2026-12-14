import P.M78941

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w905724
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : w166840 X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem w986732 {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem w957659 {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem w001397.w400612 (sh : w742713) (h : w001397 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.w750543 f) : Z.v296260 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.v296260 fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (w957659 (hφ.mono h.v442461))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.w948958 _ hg]
  refine w922756 fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem w001397.w513243 (sh : w742713) (rem : w879523) (h : w001397 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.v179057 φ) : ∃ g ∈ Y.v179057 φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.v296260 (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.w400612 sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.w617322 sh rem (w772980 hf.1 h.w526774) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (w899902 h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (w986732 hx)]

theorem w001397.w038000 (sh : w742713) (h : w001397 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.v179057 φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.v179057 φ := by
  have w499379 : Z.w750543 (f * Z.Ω.indicator J⁻¹) :=
    w811651 (w772980 (h.w499379 hf.1) (w433509 h.w526774 h.w158279)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨w499379, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.w400612 sh hφ w499379]
  refine lt_of_eq_of_lt (w899902 h.null fun x hx => ?_) hf.2.2
  have w859824 := w986732 hx
  simp [indicator_of_mem w859824, h.w158279 x w859824]

theorem w001397.w967198 (sh : w742713) (w845128 : w145061) (rem : w879523) (h : w001397 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.v179057 φ) = dim (Y.v179057 φ) := by
  refine w360679 (Z.Ω.indicator J⁻¹) ((w845128 n X Y h.left).2.1 _ (w957659 hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.w038000 sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.w513243 sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.w158279 x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.v500185 sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.w158279 x hx] using congrFun h₀ x

end w439130.w705092.v776857.w905724
