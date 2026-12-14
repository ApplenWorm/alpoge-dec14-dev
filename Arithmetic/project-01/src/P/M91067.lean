module
public import P.M84769

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

private lemma w466918 (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem w262558 : w318402 := by
  intro g τ
  rw [w004090, w105714, w466918, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end w439130.w611278

