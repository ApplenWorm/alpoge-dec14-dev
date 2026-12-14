module

public import P.M40157
public import P.M64602
public import P.M18924
public import P.M48539
public import P.M66954

@[expose] public section

namespace w883580.w129986

open NumberField

theorem w493617 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → w238839 (w761053 L) (w844987 L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (w761053 L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine w025442 fun δ hδ w472162 => ?_
  exact w510574 (w001988 L) (w924064 L) hδ w472162.le
    (h δ hδ w472162) c

end w883580.w129986
