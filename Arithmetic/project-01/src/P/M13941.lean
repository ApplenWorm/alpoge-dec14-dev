import P.M36030
import P.M60296

set_option autoImplicit false
namespace w258468
open MvPolynomial IntermediateField E291425 Set NumberField Module Height
open w259781 (w236986)

def w772194 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → w803620.v893965.v468098 σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → v752461 σ k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, v957260 k (y i) ≤ G σ * (w236986 k E - 1)
def w932892 (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → v752461 σ k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def v125222 : Prop := w932892 fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [w030724 k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, v957260 k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, v957260 k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, v957260 k (y i) ≤ B * (H + w236986 k E)
def w626514 : Prop := w932892 fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
end w258468
