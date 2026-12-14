module
public import Mathlib

@[expose] public section

namespace w387988.w514921

def w638348 : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def w210859 : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def w422226 : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def w407478 : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def w674639 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def w689542 : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def w010945 : Prop := w638348 → w210859

def w563084 : Prop := w638348 → w422226

def w773410 : Prop := w638348 → w407478

def w792790 : Prop := w638348 → w674639

def w857958 : Prop := w638348 → w689542

def w824318 : Prop := w422226 → w407478

def w182120 : Prop := w422226 → w674639

end w387988.w514921
