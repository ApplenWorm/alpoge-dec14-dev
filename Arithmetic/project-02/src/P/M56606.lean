import P.M89898
import P.M94186

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def w386538 (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * w466165 b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def w565328 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), w386538 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, v665907 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → v088177 w b u p
def w746198 : Prop := w723644 → w565328

def w370707 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → w687479, v819083 F b → ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w386538 b u A Z ∧
      w878740 F b u (ε * (ht b + 1))
def w908363 : Prop := w110534 → v265048 → w565328 → w370707

def w076735 : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w678714 p.2 b u ∧ w878740 F b u (ε * (ht b + 1))
def w286209 : Prop := w370707 → w712523 → w067722 → w076735

def w443094 : Prop := w110534 → w076735 → w527779 → Core → v724242 → w887588

end w439130.w893729.v010040
