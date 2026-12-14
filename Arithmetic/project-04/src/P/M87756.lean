module
public import P.M49767

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex

variable {g : ℕ}

def w575618 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + w384765 M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def w283235 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + w384765 M Ω m) = w458038 M Ω 1 m z * F z) →
    ∃ a : w935068 g M → ℂ, ∀ z, F z = ∑ c, a c * w304546 M Ω z c

def w317545 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w137641 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + w384765 M Ω m) = w458038 M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + w384765 M Ω m) = w458038 M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + w384765 M Ω m) = w458038 M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def w017135 : Prop :=
  w575618 → w283235 → w317545 → w430803

end w439130.w611278
