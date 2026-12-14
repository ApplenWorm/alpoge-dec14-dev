import P.M38138
import P.M16581

open scoped NNReal
noncomputable section
namespace w439130.G
open w357961 w357961.w075803

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def w182713 {A : Type} [CommRing A] (y : ι → A) : (w536022 dep → A) →+ (w536022 dep → A) where
  toFun := v099498 dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [v099498]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [v099498, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem w855414 {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (w182713 (dep := dep) y) := fun v =>
  ⟨v099498 dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [w182713, v099498]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem w838611 (hd : ∀ l, dep l ≤ n) (β : w036615 dep) : w036615.v879376 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end w439130.G
