module

public import P.M34156
public import P.M64137
import P.M65924
import P.M71230

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def w761973 (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def w051151 (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace w461013
variable {r : w879198 E E} (h : w461013 r) (ρ : w256928 r)
include h

theorem w164437 (e : E) (b : ℝ) :
    ρ.M.rel (ρ.v804236 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (w051151 ‖e‖ b) := by
  obtain ⟨W⟩ := w114815.w672952 h ρ
  rw [← w114815.w238480 h, ← w114815.w416912 h W, w114815.w165754,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem w453022 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.v804236 ξ a ⟨0, 0⟩ ⊓ ρ.v804236 η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (w585380 p q s a b) := by
  obtain ⟨W⟩ := w114815.w672952 h ρ
  have corner := w560912.w076839 (w114815.v538031 h W ξ) (w114815.v538031 h W η) a b
  rw [w114815.w119598 h W ξ η hp hq hs, w114815.w653501, w114815.w013394 W
      (le_inf (w114815.w028741 ρ _ _ _) (w114815.w028741 ρ _ _ _)) (inf_le_left.trans (w114815.w228764 ρ _ _ _)),
    w010032, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (w114815.w071116 h ρ ξ a 0)
    (ρ.M.w473026 inf_le_left _)), ← corner]
  rfl

theorem w649708 (ξ : E) (β β' : ℝ) :
    r.v832052 (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = w761973 ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.w273739
  obtain ⟨W⟩ := w114815.w672952 h ρ
  have len := ρ.w022303 (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [w256928.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [w256928.low]
  rw [high, low, w114815.w259450 h W, w114815.w165754, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [w761973, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem w898106 (ζ : E) (β β' : ℝ) :
    r.v832052 (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = w761973 ‖ζ‖ β β' := by
  rw [← h.v388146.w649708]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.w703749 _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.v480196]

end w461013
end w357961.v174784
