import P.M68059
import P.M03102
import P.M85402

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w905724
open w772194 (v506607 w142498)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure w001397 (Y Z : w166840 X n) (J : X → ℂ) : Prop where
  left : Y.w169128
  right : Z.w169128
  w375008 : ∃ h, Y.w750543 h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  w733708 : ∀ f, (v036057 Y Z).w750543 f ↔ Z.w750543 f
  w526774 : Z.w750543 J
  w158279 : ∀ x ∈ Z.Ω, J x ≠ 0
  w948958 : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.v296260 g = Y.v296260 fun x => ‖J x‖ₑ ^ 2 * g x

theorem w544384 {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := w242501 hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.v055241 i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => w296567 (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem w797888 (sh : w742713) (co : w875126) (ch : w035688) (cm : w869495) {U V : w166840 X n}
    {J : X → ℂ} {π : X' → X} (hU : U.w712291) (h : U.w575226 V J) (hπ : U.v372544 π d) :
    w001397 (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, w030584, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, w098598, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, w976298, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) w976298⟩
  · refine measure_mono_null ?_ (w550263 sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [w098598, w030584, cm n X U V J hU h _
      (w544384 hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace w001397
variable {Y Z : w166840 X n} {J f g : X → ℂ}

theorem v442461 (h : w001397 Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.w375008
  exact hu ▸ sep_subset _ _

theorem w499379 (h : w001397 Y Z J) (hf : Y.w750543 f) : Z.w750543 f := (h.w733708 f).1 (w822934 h.v442461 hf)

theorem v500185 (sh : w742713) (h : w001397 Y Z J) (hf : Y.w750543 f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.v442461
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end w001397

theorem w360679 {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end w439130.w705092.v776857.w905724
