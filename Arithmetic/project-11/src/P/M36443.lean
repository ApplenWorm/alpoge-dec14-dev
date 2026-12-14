import P.M51584

section

namespace w702762
open NumberField Module

def w077639 (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m M : ℕ, 0 < m → m ≤ M →
  w468562 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C g * (M : ℝ) ^ (1 / (g + 1) : ℝ))

def w848634 (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  w468562 {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

def w687192 (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  w468562 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

def w156827 (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  w468562 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C g * X ^ (1 + 1 / (g + 1) : ℝ))

def w921125 (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  w468562 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

def w547393 (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

def w289005 (C : ℕ → ℕ) (g : ℕ) : ℕ := C ((g + 1) ^ 3)

def w026530 (C : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) ^ (g + 3) * C (g ^ 2)

end w702762
