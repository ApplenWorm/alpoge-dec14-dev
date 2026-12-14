module
public import P.M49157

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w058463 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def w387699 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ w823174 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def w874094 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    w823174 2 γ → γ ∈ Submonoid.closure {δ | w387699 δ}

def w349210 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ,
      w201275 (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (w105714 (fromBlocks 1 (2 • B) 0 1) τ).det

def w088674 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ,
      w201275 (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (w105714 (fromBlocks 1 0 (2 • B) 1) τ).det

def w625265 : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → w823174 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ,
      w201275 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (w105714 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def w880745 : Prop :=
  w728083 → w921234 → w874094 →
    w349210 → w088674 →
      w625265 → w922117

end w439130.w611278

