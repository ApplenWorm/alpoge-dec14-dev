import P.M94511

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w614174

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem w120358 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ w109674 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem w143034 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < w109674 V a := by
  have w814983 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp w814983
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (w120358 V a w l)

end w614174

theorem w357198 : w614174 := fun _ _ _ _ _ _ _ V a =>
  ⟨w614174.w120358 V a, w614174.w143034 V a⟩

end w439130.w078010
