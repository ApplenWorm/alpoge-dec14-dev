import P.M29851
import P.M40541
import P.M24945

section

noncomputable section
namespace w403962.w322274.v786994
open NumberField Module w351061 Filter MvPolynomial

def w339979 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def w306177 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → w403962.w850248.w101243 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def w283361 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (w568087 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis w568087 T₀ → (∀ x ∈ w568087, j x ∈ κ) →
    w403962.w850248.w101243 w568087 D₀ T₀ → w403962.w850248.w101243 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def w416564 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = w440787 (some (e w)) x

open Classical in
def w504534 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', w439130.V.w449595 j u a b' = ∑ᶠ w,
    (Real.log (w440787 w (j (b w))) - w.elim 0 fun q => if ∃ k,
        w440787 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def w186184 : Prop := w439130.V.w850248.w469660 → w306177 ∧ w283361
def w345037 : Prop := w416564 → w504534

end w403962.w322274.v786994
