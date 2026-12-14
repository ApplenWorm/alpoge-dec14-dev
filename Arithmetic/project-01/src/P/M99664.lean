import P.M45727

set_option autoImplicit false
noncomputable section
namespace w848704
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def v954721 (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def v468098 (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := v954721 D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def w137014 (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def w201436.v992012 (f : w201436 k N d) (D C : ℕ) : Prop := ∀ Y, v468098 D Y →
  w486858 (f.w946676 ∩ Y) (v954721 C (f.w946676 ∩ Y)) ∧ ∀ n, w137014 n (f.w946676 ∩ Y) → w137014 C (f.w946676 ∩ Y)
def w241078 : Prop := ∀ (N d D : ℕ) (f : w201436 ℂ N d), 2 ≤ d → ∃ C, f.v992012 D C
def w176633 : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : w201436 w687479 N d, (∀ i m, v319926 ![1, (f.F i).coeff m] ≤ H) →
  f.v992012 D C ∧ ∀ Y, v468098 D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, v468098 C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ w486858 (f.small (C * η)) Z
end w848704
