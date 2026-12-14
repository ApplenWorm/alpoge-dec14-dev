module

public import P.M08298
public import P.M10499
public import P.M09622
public import P.M85479

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w972324 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o)
    (X : w131897 → Γ) (hX : w369767 X) : w225675 (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : w225675 u ≤ R := w936444.w152656 w.A.mass (v155653.IsRat.w046131 hu) hu.range
  have h2 := w648824.w678941.w491613 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end w920300.v468098.w784141
