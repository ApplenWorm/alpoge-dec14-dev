import Mathlib
import P.M77375
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.w814828.v129527
open Polynomial

theorem w695727 {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : w123946 R z) : w123946 R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem w205509 (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem w946273 : w781503 := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := w399838.K.v783589.w397363 R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, w695727 (w205509 R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, w581521.w851932.w468006 σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end w399838.w814828.v129527
