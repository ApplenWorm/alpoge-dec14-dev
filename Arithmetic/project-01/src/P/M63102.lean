import P.M94713
import P.M63895
set_option autoImplicit false

theorem w675311.w047854 : w675311.w199437 := by
  intro N c A _ G κ j
  have r := fun f => (w675311.w945029.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (w675311.w945029.v957874 _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), w675311.w945029.w999366 G _, w675311.w945029.v187697 G κ j, fun d h i => ?_,
    fun B _ ψ f => w675311.w945029.v182749 G _ ψ f⟩
  have q := w675311.w945029.v102653 (Fin.cons j κ) (fun l : Fin (c + 1) => (w675311.w945029.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
