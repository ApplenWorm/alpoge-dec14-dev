import P.M43400
set_option autoImplicit false

namespace w208684
open E291425

def v074912 (σ : ℕ) (a : w687479) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure v999155 (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : w201436 N d
  x : Fin (N + 1) → w687479
  W : Set (MvPolynomial (Fin (N + 1)) w687479)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, v074912 σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, v074912 σ (x j)
  w382262 : w702894 W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, v074912 σ (A.coeff m)

def v684442 (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : v999155 σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.w238640 D.x D.W ↔ n + (G σ).factorial ∈ D.f.w238640 D.x D.W)

def w374723 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ v684442 G

end w208684
