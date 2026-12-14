import P.M64117
import P.M13941

set_option autoImplicit false
namespace w258468.v893965
open MvPolynomial IntermediateField w848704 GT E291425 Set NumberField Module Height
open w803620.v893965 (v468098 v566686)
open w259781 (w236986)

def v992012 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  w803620.v775441 k K → w909576 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', v703907 D m g ∧ v703907 D m g' ∧ a = g / g'} = ⊤
def w978068 : Prop := w838175 fun _ B k L _ _ _ => {W : IntermediateField k L | w909576 k W}.encard ≤ B
def v006515 : Prop := w838175 fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], w909576 k W → ENat.card (W →ₐ[k] L) ≤ B
def v419420 : Prop := w096640 fun _ B K X => (∃ e, w803620.v893965.w685947 e X) → v820467 B K X
def w805659 : Prop := w096640 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 B Z ∧ ∀ e, ¬ w803620.v893965.w685947 e Z
def v028199 : Prop := w096640 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → w909576 k (adjoin k (range ξ))) → (v566686 K X).encard ≤ B
def w772194 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → v468098 σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → w909576 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, v957260 k (y i) ≤ G σ * (w236986 k E - 1)
def w932892 (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → w909576 k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def v125222 : Prop := w932892 fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [w030724 k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, v957260 k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, v957260 k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, v957260 k (y i) ≤ B * (H + w236986 k E)
def w626514 : Prop := w932892 fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def v868193 : Prop := v992012 ∧ w978068 ∧ v006515
def v819083 : Prop := v419420 ∧ w805659 ∧ v028199
def w075803 : Prop := w772194 ∧ v125222 ∧ w626514
end w258468.v893965
