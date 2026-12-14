import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w745553 : w288436 := by
  intro M _ A B
  refine ⟨A ∪ B ∪ Finset.image₂ (· * ·) A B, by intro a; simp +contextual, by intro a; simp +contextual,
    funext fun v => ?_⟩
  rw [Pi.add_apply, v510590, v510590, v510590, ← Real.log_mul (w325991 _ _).ne' (w325991 _ _).ne', ← NNReal.coe_mul]
  congr 2
  simp only [size, id, Finset.sup_union, Finset.sup_image₂_left, map_mul, NNReal.mul_sup, NNReal.sup_mul, mul_one,
    one_mul, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, sup_assoc]

end w439130.w034418.v610620
