module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial

variable {g : ℕ}

def w105714 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def w004090 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (w105714 γ τ)⁻¹

def w823174 {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def w760747 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ w667951 M τ' = κ • w667951 M τ

def w809394 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, w137641 σ → w760747 M σ (w004090 γ σ)

variable (g) in
def w090014 (M : ℕ) :
    MvPolynomial (w935068 g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} → ℂ) :=
  aeval fun c p => p.1 * w667951 M p.2.1 c

variable (g) in
def w341971 (M : ℕ) : Ideal (MvPolynomial (w935068 g M) ℂ) :=
  RingHom.ker (w090014 g M)

variable (g) in
abbrev w105443 (M : ℕ) := MvPolynomial (w935068 g M) ℂ ⧸ w341971 g M

def w936420 (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    w935068 g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def w867966
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def w940067 (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (w935068 g M) ℂ :=
  ∏ v, X (w936420 M (s v))

end w439130.w611278

