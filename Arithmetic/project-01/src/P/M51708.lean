module
public import P.M51921

@[expose] public section

noncomputable section

namespace w439130.w642147.w451509.v861911

open MvPolynomial NumberField Height Module w439130.w642147 w439130.V.w618655

def w756325 : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, v992012 s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (v209447 k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, v992012 g (w665232 (n := n) T E i)

def w892774 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), w991101 T E ρ → ∃ v, v732650 (w665232 T E) (w515614 T ρ x) v

def w850932 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : w962807 k n T → v209447 k n T → L), w991101 T E ρ →
    v732650 (w665232 T E) (w515614 T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      w015344 (w515614 T ρ x) v (w482464 T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - v852754 ρ (a i))⁻¹

def w315163 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (w515614 T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + w127683 ρ) + n * (k + 2) * finrank ℚ L

end w439130.w642147.w451509.v861911
