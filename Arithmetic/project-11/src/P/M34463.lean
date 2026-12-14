import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

section

namespace w403962.w960799

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem w355204 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

theorem w549901 (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  w960799.w355204 x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem w541291 (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

theorem w497620 : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

theorem w239066 {x : 𝓞 F} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

theorem w607883 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end w403962.w960799
