module
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.v665907
open NumberField Height

theorem w540120 : w402889 := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end w439130.V.v665907
