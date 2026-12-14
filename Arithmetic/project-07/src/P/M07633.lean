module
public import P.M33182

@[expose] public section

noncomputable section

namespace w439130.w584307

open Polynomial Real ComplexConjugate

def w603105 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → w905247 p α → Function.Injective α

def w092757 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → w905247 p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def w222695 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖w546613 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * w176423 α c i j ∧ s * w176423 α c i j ≤ exp (2 * M)

def w896089 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → w176423 α c i j ≤ E) → w591017 α c ≤ (n : ℝ) ^ 2 * E

def w749741 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    w905247 p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖w546613 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ w028890 n p q ∧ (v319926 q : ℝ) ≤ w136793 n M p.discr

def w174593 : Prop :=
  w731239 → w603105 → w092757 → w222695 → w896089 → w344316 →
    w749741

end w439130.w584307
