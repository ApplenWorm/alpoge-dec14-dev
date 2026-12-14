import P.M42829
import P.M60624

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open MvPolynomial w581521
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def v801397 (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := v568754.v990159 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def v364617 (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := w448691 Y θ b u ∧ (vanishingIdeal ℂ (v801397 Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (v801397 Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ v801397 Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem w084880 {z} : z ∈ v801397 Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [v801397, v568754.v990159, funext_iff]
def w602770 : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, w399838.B.v996760 Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, v364617 Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → v364617 Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, w299695.w042895 Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end w837530.v821721
