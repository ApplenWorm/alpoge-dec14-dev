import P.M13236
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
def w700937 : Prop := w786381 (w185926 := (w399838.Y.v836415 13)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ Λ (Q : w300491 e) (Δ : v930162 Λ Q) Z (ρ : ℝ), w135607 e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ w784683 D p 3 ∧ w625294 Q U ∧ Δ.w662836 ρ U ev g ∧
    w925180 e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def w591548 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.w180751 (e.v.σ ^ f) y y' u → ∃ u' ∈ w784683 D p 3, w977758 u u'
def w243450 : Prop := w786381 (w185926 := (w399838.Y.v836415 13)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → w300491 e)
  (a : ι → w427199 D.n (w119390 p)), w692049.v080436 p M → B < s.card → θ ∈ w234091 D p → (∀ i ∈ s, w146112 (P i) γ ∧ v035323 (P i) ((P i).v475459 θ) ∧ a i ∈ w234091 D p ∧
    (∀ k, w541669 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ w541669 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ w784683 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.w611110 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ v035323 ((P i).v475459 η) (P j)
end w581521.w380013
