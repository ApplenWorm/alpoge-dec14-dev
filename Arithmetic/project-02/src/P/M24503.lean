import P.M85888

namespace w439130.F
open NumberField

theorem w211069 (hL : w339979) (F : Type) [Field F] [NumberField F] (y : F) :
    w351061.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ w351061.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem w981046 : w674207 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have w562491 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, w948063⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : w351061.ht Y ≤ w351061.ht X + 3 * Real.log 2 := w948063 ▸ w211069 hL F X
  have w061242 : v034202 X = -(Y ^ 2) + 1 := by
    rw [w948063]; simp only [v034202]; field_simp; ring
  have w594193 : Y ^ 2 = -(v034202 X) + 1 := by rw [w061242]; ring
  have w722820 : Y + 1 = 2 * (X + 1)⁻¹ := by rw [w948063]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [w722820]; field_simp; ring
  have w948457 : w351061.ht X ≤ w351061.ht Y + 3 * Real.log 2 := hXY ▸ w211069 hL F Y
  have S := (hL F Y).2.2.2.1
  have w383021 := (hL F (-(Y ^ 2))).1
  have w851666 := (hL F (Y ^ 2)).2.2.2.2
  have w844658 := (hL F (-(v034202 X))).1
  have w486047 := (hL F (v034202 X)).2.2.2.2
  rw [← w061242] at w383021
  rw [← w594193] at w844658
  constructor <;> linarith

end w439130.F
