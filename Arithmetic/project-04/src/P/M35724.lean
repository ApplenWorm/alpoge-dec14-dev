import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w439130.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem w565735 (top bot : B → σ) (c : B → ℤ) (Z : σ → v936915) (hc : ∀ β, c β = 0) :
    v987712 (w628006 top bot c) Z = Z := by
  funext α ω
  simp [v987712, w628006, hc]

theorem w540759 (Z : σ → v936915) (α γ : σ) : w519805 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [w519805]
  · simp [w519805, Function.update_apply, h]

theorem w109276 (top bot : B → σ) (hs : v405171 top bot) (c : B → ℤ) (Z : σ → v936915) (β : B) :
    v987712 (w628006 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [v987712, w628006]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem w287500 [DecidableEq B] (top bot : B → σ) (hs : v405171 top bot) (c : B → ℤ) (Z : σ → v936915) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    v987712 (w628006 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      w519805 (v987712 (w628006 top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [w519805, Function.update_self]
    rw [w109276 top bot hs]
    simp only [v987712, w628006]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [w519805, Function.update_of_ne hα]
    simp only [v987712, w628006]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have w713276 : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, w713276]
    · simp [hβ]

theorem w504929 [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end w439130.E.w816080
