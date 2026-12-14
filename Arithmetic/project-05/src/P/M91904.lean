module
public import P.M89142

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure w464983 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  w667821 : Fin (r₁ + 1) → Fin (r + 1)
  w810337 : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  w042146 : ∀ d, (w810337 d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (w667821 d) * w810337 d
  w223354 : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, w667821 d = b ∧ aeval x (Φ d) ≠ 0

end w387988.w430892
