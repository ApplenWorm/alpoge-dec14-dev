import P.M18942
import P.M34512

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w355570
open w772194 (v506607 w142498)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : w166840 X n} {π : X' → X}

theorem w173242 (hU : U.w169128) (hπ : U.v372544 π d) : (U.pull π).w169128 := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := w101348 (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem w283569 (sh : w742713) (hU : U.w169128) (hπ : U.v372544 π d) : (U.pull π).v957260 = d * U.v957260 := by
  obtain ⟨ξ, hξ⟩ := w060488 hU.1
  rw [← (sh n X' _ (w173242 hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := w398766 (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).v288850 ξ = π ⁻¹' U.v288850 ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem w360974 (hπ : U.v372544 π d) {O : Set (v506607 n)} {σ : v506607 n → X'} (h : (U.pull π).w166675 O σ) :
    U.w166675 O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem w676910 (hπ : U.v372544 π d) {f : X → ℂ} (hf : U.w750543 f) : (U.pull π).w750543 (f ∘ π) :=
  fun O _ h => hf O _ (w360974 hπ h)

theorem w236862 (hπ : U.v372544 π d) {f : X → ℂ} (hf : U.w418478 f) : (U.pull π).w418478 (f ∘ π) := by
  obtain ⟨w499379, a, C, h⟩ := hf
  exact ⟨w676910 hπ w499379, a, C, fun z hz => h _ hz⟩

theorem w664479 (hπ : U.v372544 π d) {B : X → ℝ} (hB : U.w026923 B) : (U.pull π).w026923 (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => w236862 hπ (hW i), fun z hz => h _ hz⟩

theorem w372126 (hπ : U.v372544 π d) {φ : X → ℝ} (hφ : U.w021741 φ) : (U.pull π).w021741 (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (w664479 hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem w829069 (hπ : U.v372544 π d) {V : w166840 X n} {J : X → ℂ} (hd : 0 < d) (hV : U.w575226 V J)
    (hm : ∀ f, (U.pull π).w418478 f → (V.pull π).w418478 f) : (U.pull π).w575226 (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, w976298, hp⟩, -, w513829, hJ₀, w557112⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := w976298 ▸ sep_subset _ _
  have w482108 : V.v372544 π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨w173242 hs w482108, ?_, ⟨h ∘ π, w236862 hπ hh, ?_, fun i => ?_⟩, hm, w236862 w482108 w513829,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => w557112 O _ (w360974 hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, w482108.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [w976298]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, w236862 hπ hf, fun z hz => he _ hz⟩

end w439130.w705092.v776857.w355570
