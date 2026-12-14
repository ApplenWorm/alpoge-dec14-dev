module

public import P.M54509

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496

def w178482 : Prop := ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : w689164 α),
  x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ w570545 x * (4 + w570545 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      v560712 (A.red P (x.eval f)) (x.eval V) ≤ w966652 (fun a => v560712 (A.red P (f a)) (V a)) x + w570545 x * η

theorem w869264 (r2 : w678882) (w066881 : v773960) : w178482 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := w066881 A d α f D η x hx hη
  exact ⟨B, hB, fun P w982678 V => (r2 A d P α f V x (w689164.v783589.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P w982678))⟩

end w439130.E.w175802
