module

public import P.M53265

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset w656522} {E : Finset ℝ}

abbrev w136502 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    (w992292 E → Fin n → w152394 ρ κ I j) → ℚ :=
  v804236 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (w158275 s I E j) n τ

def w240809 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) : w992292 E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - w514920 (s.x i) I j
  | _, _ => 0

abbrev w297801 (τ : w992292 E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev w110606 (τ : w992292 E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end w357961.v174784
