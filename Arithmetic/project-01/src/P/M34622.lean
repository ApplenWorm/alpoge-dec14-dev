import P.M08415
import P.M84160

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w439130.w906888

def w699201 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), w653020 p c → ∃ π : ∀ N : ℝ, v129527 (w357961.w080701.w702044 p) dep →ₗ[w357961.w080701.w702044 p] w461399 p dep (w357961.w080701.w702044 p) N,
    v411299 p dep (w357961.w080701.w702044 p) π (w888348 p dep c (w357961.w080701.w702044 p)) ∧
      ∀ y : ι → v608917 p, w785776 π (v908241 dep c (w357961.w080701.w702044 p) y) y

end w439130.w906888.w731238.w853034
