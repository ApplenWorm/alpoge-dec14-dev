module
public import P.M56484
public import P.M97282

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

abbrev w184290 : Fin 2 → ℕ := fun _ => 2

def w755173 (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def w582686 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (v129527 (w080701.w702044 p) w184290) :=
  aeval (w317477 p w184290 (w080701.w702044 p)) Φ

def w990496 : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), v999155 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ 8 * δ * (Real.log (max 1 (w859874 Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : v129527 (w080701.w702044 p) w184290) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ w271546 p w184290 (w080701.w702044 p) (w755173 a b) e ∧
    ev (w080701.w702044 p) w184290 (w664217 p (w080701.w702044 p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → v129527 (w080701.w702044 p) w184290), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ w271546 p w184290 (w080701.w702044 p) (w755173 a b) (e + w755173 a b i * K - δ * ν)) ∧
      w199037 p w184290 (w080701.w702044 p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (w582686 p Φ).coeff 0 ^ (p * (ν - j)) * (w582686 p Φ).coeff 1 ^ j * A j

end w439130.v447140
