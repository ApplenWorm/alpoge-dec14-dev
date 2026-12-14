import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p o : ℕ}

private theorem w729520 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) := by
  have h := (w536483 (ι := ι) (1 : w234091 p o) 2).comp
    (w080701.w546029 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [w523928, w080701.v099498, Equiv.arrowCongr, finTwoEquiv]

private theorem w281114 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => w357546 ι (v663444 k.toNat : w617383 p o)) false
      (w357546 ι (∑ k : Bool, (if k then z else 1) • v663444 k.toNat : w617383 p o)) =
      w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, w357546, w080701.w964112, w080701.w246463]
  cases b <;> simp [w523928, add_comm]

private theorem w505792 (z : ZMod (p ^ (o + 1))) :
    v642264 (v663444 0 + z • v663444 1 : w617383 p o) (o + 1) = v657442 (∑ k : Bool, (if k then z else 1) • v663444 k.toNat : w617383 p o) := by
  simp [v642264, v657442, add_comm]

theorem w632240 : w043785 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨w729520 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, w807418⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.w284285 z).map hφ := by
    refine w816164.ext ?_ ?_
    · rw [up]
      change _ = w169362 hφ (X.w284285 z).up
      rw [w248723.w744189, w169362, val _ (.inl (w616680 _ _)), w505792]
      rfl
    · rw [w807418]
      change _ = w169362 hφ (X.w284285 z).w807418
      rw [w248723.w152944, w169362, val _ (.inr (w995239 _ _))]
      rfl
  rw [← hNX, ← w281114 ι z]
  exact hN

end w439130.w906888.w565755
