import P.M70611
import P.M57826

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w162871

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem w377555 (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) :
    w166840.w712291 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨w498878 hU.1 (fun y hy => hU.2.1 y (hK hy)) ((v151688 hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := w373724 hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.v288850 ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (w412877 hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.v288850 ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end w162871

theorem w807341 : w302576 := by
  intro w846178 n X _ U hU
  have hc : IsPreconnected {ξ : v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := w060488 hU.1
    simpa using (w846178 n univ _ isOpen_univ isPreconnected_univ (w247572 U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => w162871.w759533 hU hc (ξ := ξ)
  refine ⟨w162871.v151688 hU, hd, fun O => w162871.w064015 hU hd,
    fun O σ h ξ => w162871.w412877 hU h, w162871.w292701 hU,
    fun f => w162871.w950735 hU, fun w976298 f hf w713276 => ?_,
    fun x => w162871.w377555 hU⟩
  have h := w162871.w042536 w846178 hU w976298 hf w713276
  exact ⟨h, w162871.w771083 w846178 hU hf h⟩

end w439130.w705092.v776857
