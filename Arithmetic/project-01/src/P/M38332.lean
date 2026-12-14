import Mathlib
import P.M28223

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071

open UpperHalfPlane ModularForm

noncomputable section

abbrev w340002 : Type := algebraicClosure ℚ ℂ

def w796585 (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def w528275 (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = w796585 τ ∧ y = w796585 τ'

def w974330 (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = w796585 τ

def w895908 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then w974330 (x i) else ∃ N : ℕ, w528275 N (x i) (x k)

def w227577 {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def w687955 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def w248628 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), w974330 c → ∃ x ∈ w227577 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ w227577 p, ¬ w528275 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def w924622 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → w248628 p →
        {x | x ∈ w687955 p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ w895908 x i k ∧ w895908 x i' k'}.Finite

def w687323 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ w687955 p ∧ ∀ i : Fin n, w974330 (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ w687955 p, ∃ y ∈ w687955 p, x i ≠ y i) → (∃ x ∈ w687955 p, ∃ y ∈ w687955 p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ w687955 p, w528275 N (x i) (x k)

theorem w800653 (τ : ℍ) : w796585 τ * discriminant τ = E₄ τ ^ 3 := by
  unfold w796585
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem w740439 : w974330 (w796585 UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem w652070 (τ : ℍ) : w528275 1 (w796585 τ) (w796585 τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem w684496 (x y : ℂ) : ¬ w528275 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem w637855 (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        w248628 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ w227577 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end w099071
