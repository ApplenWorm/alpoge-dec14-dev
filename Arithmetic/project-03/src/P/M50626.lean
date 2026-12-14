module
public import P.M46431
public import P.M60167
public import P.M46274
public import P.M21468
public import P.M20477
public import P.M75400
public import P.M62944
public import P.M60445

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex w960567

def w074033 (g : ℕ) : ℕ :=
  w261005.w128037 g (w234762 g)

def w256296 : Prop :=
  ∀ g M : ℕ, w074033 g ≤ M → w351830 g (w234762 g) M

def w456321 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → w302767 g N (2 * N)

def w362465 : Prop :=
  ∀ g : ℕ, w277538 g 12

def w563962 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, w261005.w128037 g c ≤ M →
    w351830 g c M

def w560273 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ → ∃ ε : w935068 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧
        ∀ τ, w137641 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c

def w177321 : Prop :=
  w560273 → w456321

def w177665 : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * w304546 M τ z c) →
            IsUnit (w105714 γ τ).det ∧ A = (w105714 γ τ)⁻¹ᵀ

def w147327 : Prop :=
  w680413 → w252866 → w177665

def w992650 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    w823174 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ,
      w201275 γ τ s ∧ s ^ 2 = (w105714 γ τ).det

def w249077 : Prop :=
  w728083 → w921234 → w874094 →
    w349210 → w088674 →
      w625265 → w992650

def w230993 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    w823174 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
      w365219 (w004090 γ τ) 0 0 ((w105714 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (w105714 γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (w105714 γ τ)⁻¹ᵀ) *ᵥ z)) *
          w365219 τ 0 0 z ^ 2

def w397195 : Prop :=
  w728083 → w992650 → w230993

def w248994 : Prop :=
  w177665 → w230993 →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        w823174 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c =
              h z * w304546 M τ z c) →
              h 0 ^ 2 = (w105714 γ τ).det

end w439130.w611278
