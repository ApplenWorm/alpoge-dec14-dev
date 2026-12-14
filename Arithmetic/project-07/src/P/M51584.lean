module
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

noncomputable section
namespace w702762
open NumberField Module

abbrev w061165 : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance (K : w061165) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2

def w468562 (S : Set w061165) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x

def w364324 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m : ℕ, 0 < m →
  w468562 {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C * (m : ℝ) ^ ε)

def w839030 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ D : ℕ, 0 < D →
  w468562 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C * (D : ℝ) ^ ε)

def w472830 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  w468562 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C * X ^ (1 + ε))

open Classical in
def index (K : w061165) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def w424840 : Prop := ∀ d a : ℕ, 0 < a → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  w468562 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C * X ^ (1 / (a : ℝ) + ε))

def w956116 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C * |(discr K : ℝ)| ^ ε

end w702762
