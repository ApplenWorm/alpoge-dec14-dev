import P.M04503

namespace w595962

open Matrix

variable {g h : ℕ}

def w725534 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * w382696 Ω = w382696 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def w901188 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → w957564 Λ W → w836993 (w382696 W) j →
  w687449 j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w242173.K.w421579 Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ (∀ z ∈ v610481 Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      w725534 Ω W (H t).factorial

def w430110 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : w807688.w870640) [NumberField L]
  (z : w644027 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → w242173.K.w421579 W →
  w450381 n W → w725534 z.Ω W k → w450381 (H n) z.Ω

end w595962
