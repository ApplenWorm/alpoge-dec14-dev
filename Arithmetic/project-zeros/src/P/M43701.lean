module

public import P.M08298
public import P.M16826

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w855313

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w626253 {y : w889322 w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : v542217 y R D o) :
    w117493 y ≤ R + o := by
  classical
  by_cases hX : ∃ X : w131897 → Γ, w369767 X
  · obtain ⟨X, w815779⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X w815779
    have hn : w225675 y' ≤ R := w668816 w hR hy'
    have ht : w225675 (y.Y X) ≤ dist (y.Y X) y' + w225675 y' := dist_triangle _ _ _
    rw [w865476 y X w815779]
    rw [dist_comm] at hd
    linarith
  · have h0 : w117493 y = 0 := by
      unfold w117493
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end w920300.v599355.w855313
