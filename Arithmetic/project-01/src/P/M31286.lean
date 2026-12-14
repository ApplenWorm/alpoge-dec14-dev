import Mathlib
import P.M83831
import P.M34819

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open w099071 w211692 w160848 MvPolynomial

noncomputable section

variable {n : ℕ}

def w350593 (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def w239815 (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = w455328 q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def w619699 (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, w528275 N (x a) (x i)

def w059199 (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | w619699 (w687955 q) r} : ℕ) : ℤ) - (w455328 q : ℤ)

def w348806 (w309973 : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → w309973 q < w309973 q'

def ex (n : ℕ) : ℕ := w731930 3 (n + 8)

def w296383 : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → w350593 Set.univ δ p → w348806 w059199 p q →
    w239815 Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ w687955 q, ∃ y ∈ w687955 q, x i ≠ y i) →
      (∀ x ∈ w687955 q, w528275 N (x i) (x k)) → N ≤ δ ^ ex n

def w131897 (n δ A B D : ℕ) : ℕ := w731930 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def w133511 (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | w348806 w316019 p q}.Finite ∧ {q | w348806 w316019 p q}.ncard ≤ ω ∧ ∀ q, w348806 w316019 p q → w239815 K ω q ∧
    (∀ i c, w974330 c → (∀ x ∈ w687955 q, x i = c) → w843272 ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ w687955 q, ¬ w974330 (x i)) → (∀ x ∈ w687955 q, w528275 N (x i) (x k)) → N ≤ ω

def w385621 : Prop :=
  ∀ A B : ℕ, 1 ≤ A → w733392.w386165 A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (w099071.C.w297251 t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (w099071.C.w297251 t) K₀ → Module.finrank (w099071.C.w297251 t) K₀ ≤ D →
      w350593 K₀ δ p → w133511 K₀ (w131897 n δ A B D) p

end

end w510821
