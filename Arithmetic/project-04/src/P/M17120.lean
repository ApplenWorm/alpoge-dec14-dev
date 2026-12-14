import P.M55354
import P.M95326
import P.M24865
set_option autoImplicit false

noncomputable section
namespace w258468.w042239
open IntermediateField GT Set MvPolynomial
theorem v233583 (le : w258468.w681056) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → w909576 k W → v752461 (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, v452230 cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := w258468.w824401.w499190 (hm σ).1 ((hm σ).2 k W w803620.w824401.w281695 ((w175838 j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem v036057 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : w803620.v893965.v468098 δ X) : w803620.v893965.v468098 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end w258468.w042239
