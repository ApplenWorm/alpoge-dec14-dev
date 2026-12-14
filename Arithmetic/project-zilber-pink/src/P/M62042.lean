import P.M16108
import P.M58527
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w063082 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 (g + r) d e))
  (Γ : Subgroup (w467740 (g + r))) (C : ℝ), w925139 h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ w982834 g r) →
  (∀ γ ∈ Γ, w419489 γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(w833695 (sym p.2.1 : w300491 (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, w779923 (sym p.2.1 : w300491 (g + r)) - w779923 (sym q.2.1 : w300491 (g + r)) ∈ w228282.v015092 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, w155687 Y →
      A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)
end w228282.w642562
