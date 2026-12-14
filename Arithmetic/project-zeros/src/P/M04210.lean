module
public import P.M03453
public import P.M05874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w862392 (β : ℝ) (r : ℕ) (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold w288658
  exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w021946 β r + 2 * r by omega)

theorem w787781 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : v974137 y S Λ e) :
    v974137 (v640107 (β := β) y) S ((w021946 β r + 1) * Λ) ((w021946 β r + 1) * e) := by
  have hl : ∀ l : Fin (w021946 β r + 1), v974137 (w889322.smul (w398373 β r l) y) S Λ e := fun l => by
    have ht : ((w398373 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w862392 β r l
    exact w132258 (w171939 _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := w283755 hl
  push_cast at hp
  exact w892367 _ hp

end w920300.v468098.w211720
