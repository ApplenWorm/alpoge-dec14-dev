import P.M67267

noncomputable section
namespace w439130.v861911.w428741
open Height

namespace w055092

def v918387 {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem w202388 {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (v918387 u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [v918387]
  · intro t _ ht
    simp [v918387, ht]
  · simp

end w055092

open w055092 in
theorem w770923 : w055092 := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ v918387 := by
    funext u
    exact (w202388 z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ v918387) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end w439130.v861911.w428741
