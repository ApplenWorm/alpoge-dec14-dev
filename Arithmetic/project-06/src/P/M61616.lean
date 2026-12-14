import Mathlib

noncomputable section
namespace w439130.w660845
open MvPolynomial

def v436608 (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def v686540 (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def w376862 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), v686540 f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ v436608 δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ v436608 δ H)

def w406100 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), v686540 f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ v436608 δ H

def v034165 (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def w489765 : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, v034165 L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, v034165 L x y = 0)

end w439130.w660845
