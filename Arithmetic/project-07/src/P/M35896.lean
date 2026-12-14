module
public import P.M65594

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

def w330378 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → w013086 e = 1 →
  w248526 e ≤ B → w248526 z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      w248526 (w008284 y) ≤ w248526 e ∧ w248526 (w008284 (z - y)) ≤ w248526 e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def w783953 (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  w075430 4 n a ≤ K ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2

def v099147 : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), w248526 x₁ = m → w248526 x₂ = m →
  w248526 x₃ = m → w248526 x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def w815862 : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ w013086 x ∧ (∀ i, w013086 x ∣ x i) ∧ (x ≠ 0 → 0 < w013086 x ∧ w013086 (w008284 x) = 1) ∧
    x = w013086 x • w008284 x ∧ w248526 (w008284 (-x)) = w248526 (w008284 x) ∧
    (x ⬝ᵥ y = 0 ↔ w008284 x ⬝ᵥ y = 0 ∨ x = 0) ∧ w248526 (w008284 x) ≤ w248526 x

def v516805 : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ w141157 d n, ∀ q ∈ w141157 d n, ({w398963 : (Fin d → ℤ) × (Fin d → ℤ) |
    w398963.1 ∈ w141157 d n ∧ w398963.2 ∈ w141157 d n ∧ R p q w398963.1 w398963.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ w141157 d n, ∀ s ∈ w141157 d n, ({w837989 : (Fin d → ℤ) × (Fin d → ℤ) |
    w837989.1 ∈ w141157 d n ∧ w837989.2 ∈ w141157 d n ∧ R w837989.1 w837989.2 r s}.ncard : ℝ) ≤ K) →
  w876987 d n R a ≤ K * w271733 d n a ^ 2

def w148597 : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → w876987 d n R a ≤ w876987 d n S a) ∧
  w876987 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ w876987 d n R a + w876987 d n S a ∧
  w876987 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = w876987 d n R a

def v579857 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  w876987 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * w271733 d n a ^ 2

def v215992 : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ w262071 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    w262071 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ w262071 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def w404974 : Prop := ∀ C : ℝ → ℝ, w330378 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  w876987 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ w262071 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2

def w634213 : Prop := ∀ C : ℝ → ℝ, w330378 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  w876987 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ w262071 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2

def w834472 : Prop := ∀ C : ℝ → ℝ, w330378 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → w876987 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ w262071 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2

end w439130.w979832.w483981
