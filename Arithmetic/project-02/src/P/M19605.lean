import P.M12227

noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w439130.w906888 w439130.w906888.w682013

theorem w266425 : w065523 := by
  intro A S
  rw [v747052.Sub.w791961 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.w530411 ⊥ ⊥ (v747052.v968609.bot _) (v747052.v968609.bot _), v747052.Sub.w115546]
  have w063764 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (v747052.v968609.bot _), v747052.Sub.v985778]
  linarith

end w439130.w906888.v602443.w514021
