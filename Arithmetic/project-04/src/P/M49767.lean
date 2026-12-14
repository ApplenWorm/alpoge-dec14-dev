module
public import P.M48316

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex

variable {g : ℕ}

def w384765 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g ⊕ Fin g → ℤ) : Fin g → ℂ :=
  (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def w458038 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (m : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (e * (-(Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ
      Ω *ᵥ fun j => (M : ℂ) * m (Sum.inl j))) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ z)))

def w996962 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + w384765 M Ω m) * H z = G z * H (z + w384765 M Ω m)) →
    ∃ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (A B : (Fin g → ℂ) → ℂ), Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ m z, A (z + w384765 M Ω m) = exp (α m + β m ⬝ᵥ z) * A z) ∧
      (∀ m z, B (z + w384765 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def w520125 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (B : (Fin g → ℂ) → ℂ), Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + w384765 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) →
    ∃ (e : ℕ) (S : (Fin g → ℂ) → ℂ), Differentiable ℂ S ∧ (∃ z, S z ≠ 0) ∧
      ∀ m z, S (z + w384765 M Ω m) * exp (α m + β m ⬝ᵥ z) = w458038 M Ω e m z * S z

def w430803 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + w384765 M Ω m) = w458038 M Ω e m z * F z) →
    ∃ P : MvPolynomial (w935068 g M) ℂ, P.IsHomogeneous e ∧
      ∀ z, F z = eval (fun c => w304546 M Ω z c) P

def w446261 : Prop :=
  w996962 → w520125 → w430803 → w334772

end w439130.w611278
