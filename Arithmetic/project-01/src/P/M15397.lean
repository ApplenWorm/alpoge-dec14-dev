import Mathlib
import P.M28223
import P.M38332
import P.M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692

noncomputable section

open MvPolynomial

abbrev w840895 (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) w099071.w340002

def w245186 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def w071378 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ w245186 p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def w172572 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → w099071.w340002, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap w099071.w340002 ℂ (Q v)}

def w029248 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def w721536 {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def w228761 {n k : ℕ} (p : Ideal (w840895 n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (w840895 n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def w488770 {n k : ℕ} (p : Ideal (w840895 n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), w099071.w974330 c → ∃ P ∈ w172572 p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ w172572 p, ¬ w099071.w528275 N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ w172572 p, w721536 a P ≠ 1

def w264203 {n k : ℕ} (p : Ideal (w840895 n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ w172572 p, w721536 a P = c

def w759166 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ w245186 p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    w099071.w895908 (w029248 P) i i' ∧ w099071.w895908 (w029248 P) i₂ i₂'}

def w185412 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ w071378 p ∧ (∃ i i' : Fin n, w099071.w895908 (w029248 P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ w721536 a P = 1}

def w418269 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ w071378 p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    w721536 a P = 1 ∧ w721536 a' P = 1}

def w902096 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → w488770 p → (w759166 p).Finite

def w347849 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → w488770 p → (w185412 p).Finite

def w354531 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ w172572 p, w721536 a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ w264203 p a) → (w418269 p).Finite

def w310472 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ w172572 p, w721536 a P ≠ 1) → (w418269 p).Finite

def w226938 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → w488770 p → (w418269 p).Finite →
      (w759166 p ∪ w185412 p ∪ w418269 p).Finite

end

end w211692
