module
public import P.M58111

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

theorem w778826.w221797 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      w025190 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = w025190 c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, w451795, w463900⟩ := H.w439961
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ]
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one, one_mul]
  obtain ⟨Y₁, w019538⟩ := w463900 ψ hψ τ₂
  obtain ⟨Y₂, w049951⟩ := w463900 _ w557112 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(w049951 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (w019538 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [w451795 ψ hψ g]

end w387988
