import Mathlib.NumberTheory.Height.NumberField
import P.M79049

section

open w403962.v724242
namespace w595962

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def w252331 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def w450381 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : w158202) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), w252331 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end w595962

end

section

open w403962.w864268 w403962.v724242
namespace w595962

theorem w939134 {K : w158202} (X : w440208 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (w752377 X) → _) (u : _ →+ w511088 X σ),
      w573454 (U := U) t u := by
  obtain ⟨c⟩ := w594897 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end w595962

end
