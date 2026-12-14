import P.M04366

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w355570

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : w166840 X n} {π : X' → X}

theorem w399239 (hπ : U.v372544 π d) {f : X' → ℂ} (hf : (U.pull π).w750543 f) :
    U.w750543 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := w242501 hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have w494166 : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have w291618 : ∀ z, (U.pull π).w166675 (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨w494166, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.v055241 z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (w291618 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => w583274 (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (w494166.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem w081041 (g : X' → ℝ≥0∞) : (U.pull π).v296260 g = U.v296260 fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).v288850 ξ = ⋃ x ∈ U.v288850 ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.v288850 ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem w094828 (hπ : U.v372544 π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).v372544 ϖ e) : U.v372544 (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨w101348 hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, w398766 (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end w355570

theorem w081256 : w085682 := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨w355570.w173242 hU hπ, w355570.w283569 sh hU hπ, fun _ => w355570.w676910 hπ,
    fun _ => w355570.w236862 hπ, fun _ => w355570.w664479 hπ,
    fun _ => w355570.w372126 hπ, fun _ => w355570.w399239 hπ, w355570.w081041,
    fun _ _ hd => w355570.w829069 hπ hd, fun _ _ _ _ => w355570.w094828 hπ⟩

end w439130.w705092.v776857
