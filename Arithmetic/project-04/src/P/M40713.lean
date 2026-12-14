module
public import P.M63913
public import P.M84279

@[expose] public section

namespace w387988

theorem w484978 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    w736966 p g T = w862880.v655071 p g T :=
  rfl

theorem w956558 : w418246 := by
  intro p _ g T hT hT₀
  rw [w484978]
  exact w862880.w574760 g hT hT₀

end w387988
