module
public import P.M96927

public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w188399 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    v818239 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [v818239, w126728, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem w285360 {K : Type} [Field K] [NumberField K] (a : K) :
    w321066 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have w713276 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [w321066, w819823, h1, w188399 _ w713276, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem w070094 : w819183 :=
  ⟨fun _ _ _ a => w285360 a, fun _ _ _ _ x hx => w188399 x hx⟩

end w439130.v447140.v804606
