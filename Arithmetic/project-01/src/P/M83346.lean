import Mathlib
set_option autoImplicit false

noncomputable section
namespace w396564
open MvPolynomial Filter

abbrev v921748 (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev w509195 (K : Type) [Field K] := v921748 K ≃ₐ[K] v921748 K
section
variable {K : Type} [Field K]
def v089970 (f : w509195 K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def v957260 (f : w509195 K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def w632861 (f : w509195 K) : Prop := ¬ ∃ c, ∀ n : ℕ, v957260 (f ^ n) ≤ c
def w949109 (f : w509195 K) : Set (Fin 2 → K) := Function.periodicPts (v089970 f)
def w430761 (P : v921748 K) : Set (Fin 2 → K) := {x | eval x P = 0}
def v527166 (f : w509195 K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : w509195 K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (v089970 σ) = C
def w697109 (f g : w509195 K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def w133511 (f g : w509195 K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (v921748 K), (∀ P ∈ T, Irreducible P ∧ v527166 f (w430761 P) ∧ v527166 g (w430761 P)) ∧ (S \ ⋃ P ∈ T, w430761 P).Finite
end

def w828744 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : w509195 K), w632861 f →
  ∀ P : v921748 K, Irreducible P → ((w949109 f ∩ w430761 P).Infinite ↔ v527166 f (w430761 P))
def w115314 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : w509195 K), w632861 f → w632861 g →
  (¬ w697109 f g ↔ w133511 f g (w949109 f ∩ w949109 g))

abbrev w687479 : Type := AlgebraicClosure ℚ
def v319926 (x : Fin 2 → w687479) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : w509195 w687479) (ε : ℝ) : Set (Fin 2 → w687479) :=
  {x | ∃ᶠ n : ℕ in atTop, v319926 (v089970 (f ^ n) x) + v319926 (v089970 (f ^ n)⁻¹ x) ≤ ε * v957260 (f ^ n)}
def w691679 : Prop := ∀ f : w509195 w687479, w632861 f → ∀ P : v921748 w687479, Irreducible P → ¬ v527166 f (w430761 P) →
  ∃ ε > 0, (small f ε ∩ w430761 P).Finite
def w337897 : Prop := ∀ f g : w509195 w687479, w632861 f → w632861 g → ¬ w697109 f g → ∃ ε > 0, w133511 f g (small f ε ∩ small g ε)

end w396564
