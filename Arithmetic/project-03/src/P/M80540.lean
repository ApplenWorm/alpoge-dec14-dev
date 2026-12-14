module
public import P.M43861
public import P.M08399

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w670011 : w902394 := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have w986238 : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (w103222 K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, w986238, h2]
  simp

end w439130.v447140.v804606
