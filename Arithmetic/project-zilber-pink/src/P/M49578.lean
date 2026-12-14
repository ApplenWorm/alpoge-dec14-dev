import P.M43593

set_option autoImplicit false
noncomputable section
namespace w581521.Top
open Matrix Lie

def w934732 : Prop := ∀ m (L' : w148367 m), ∀ J' ∈ w715738 L', ∀ E' r A (P' : w290982 L' J' E' (r := r) A ⊤) E, w296332 E' → w296332 E → E' ≤ E →
  ∃ (n : ℕ) (L : w148367 n) (φ : Matrix (Fin n) (Fin m) ℤ), v200799 L L' φ ∧ w041377 φ *ᵥ J' ∈ w715738 L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : w427199 n ℚ) (x : w295602 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : w290982 L (w041377 φ *ᵥ J') E A ⊤, P.v359527 ∧ P.μ = P'.μ
theorem w423441 (h : w934732) : w745613 := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end w581521.Top
