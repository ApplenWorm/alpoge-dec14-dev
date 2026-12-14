module

public import P.M68732

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

def Le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (ξ : w889322 w Γ) (y : w889322 w Δ) (δ : ℝ) :
    Prop :=
  (∀ d, Function.Bijective fun a => act a d) ∧
    ∀ (A : w131897 → Γ) (X : w131897 → Δ), w369767 (fun o => (A o, X o)) →
      dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) ≤ δ

def w961946 {σ : Type} {Q q : σ → ℕ} (a : ∀ α, ZMod (Q α)) (d : ∀ α, ZMod (q α)) : ∀ α, ZMod (Q α) :=
  fun α => a α + ((d α).val : ZMod (Q α))

end w920300
