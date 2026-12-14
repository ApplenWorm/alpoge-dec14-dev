import Mathlib
import P.M38332
import P.M22590
import P.M14070

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848

open UpperHalfPlane w099071

noncomputable section

def w731930 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ w731930 k x

def w927159 (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def w488775 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (w731930 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def w632472 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * w488775 n δ B e A D) ^ w927159 B

def w047238 {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def w174506 {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def w843272 (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = w796585 τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def v721114 {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (w099071.C.w297251 t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, w974330 (x i) → w843272 X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ w974330 (x i) → w528275 N (x i) (x k) → (N : ℝ) ≤ X

def w365742 : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → w047238 δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → w534286 {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (w290948 p i k i' k' X).Finite ∧
          ((w290948 p i k i' k' X).ncard : ℝ) ≤
            (w731930 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def w491086 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ w687955 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ w895908 x i k ∧ w895908 x i' k'}

def w133879 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (w099071.C.w297251 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (w099071.C.w297251 t) K₀ → Module.finrank (w099071.C.w297251 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → w047238 δ p →
      w174506 (K₀ : Set ℂ) p → w248628 p →
        (w491086 p).Finite ∧ ((w491086 p).ncard : ℝ) ≤ w488775 n δ B e A D ∧
          ∀ x ∈ w491086 p, v721114 K₀ (w488775 n δ B e A D) (w632472 n δ B e A D) x

def w299777 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (w099071.C.w297251 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (w099071.C.w297251 t) K₀ → Module.finrank (w099071.C.w297251 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → w047238 δ p →
      w174506 (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ w687955 p, ∃ y ∈ w687955 p, x i ≠ y i) → (∃ x ∈ w687955 p, ∃ y ∈ w687955 p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ w687955 p, ¬ w528275 N (x i) (x k)) →
        {x | x ∈ w687955 p ∧ w974330 (x i) ∧ w974330 (x k)}.Finite ∧
          (({x | x ∈ w687955 p ∧ w974330 (x i) ∧ w974330 (x k)}.ncard : ℕ) : ℝ) ≤ w488775 n δ B e A D ∧
            ∀ x ∈ w687955 p, w974330 (x i) → w974330 (x k) →
              v721114 K₀ (w488775 n δ B e A D) (w632472 n δ B e A D) x

theorem w279171 (x : ℕ) : w731930 0 x = x := rfl
theorem w835149 (k x : ℕ) : w731930 (k + 1) x = 2 ^ w731930 k x := rfl
theorem w701839 : w731930 2 3 = 256 := by decide
theorem w843272.w316847 {X : ℝ} {x : ℂ} (h : w843272 X x) : w974330 x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem w652505 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : w174506 Set.univ p := by
  unfold w174506
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end w160848
