import P.M12807
import P.M68069
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132
open w901613 MvPolynomial Module w955610
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev w418758 (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def w488775 (K : ℕ) (p : w418758 ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def w413139 (P : v514832 L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def w561243 (ξ : Fin (ν + 1) → w418758 ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure v930162 (Φ : Fin (ν + 1) → v514832 L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → w418758 ν L) (β : L) : Prop where
  ne : (w561243 ξ).det ≠ 0
  w936143 : β ≠ 0
  int : ∀ a, w488775 O K (ξ a) 1
  phi : ∀ a, w488775 O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  w648733 : ∀ a, w413139 O (C β⁻¹ * Φ a) e
  high : ∀ (P : v514832 L ν) (n : ℕ), w413139 O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (w561243 ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (w611616 ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def w637976 (a : ℕ) (ξ : Fin (ν + 1) → w418758 ν L) (β : L) : L :=
  (Matrix.of fun α γ : w611616 ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : v514832 L ν)).coeff γ.1).det
end

end
end w985791.w524132
