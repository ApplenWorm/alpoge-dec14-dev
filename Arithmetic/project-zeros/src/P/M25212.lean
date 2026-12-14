module

public import P.M70436

@[expose] public section

noncomputable section
namespace w920300.w541013.w964170
open w357961 w357961.w903466

variable {X : Type*} [MetricSpace X] [w903466 X]

theorem w736764 (x x' z : X) : |w530770 x z - w530770 x' z| ≤ dist x x' * (w225675 x + w225675 x' + w225675 z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have w456038 : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have w475049 : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : w530770 x z - w530770 x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [w530770, w225675]; ring
  obtain ⟨w079825, w249367⟩ := abs_le.mp w456038
  obtain ⟨w979600, w498422⟩ := abs_le.mp w475049
  have m1 := mul_le_mul_of_nonneg_left he hd
  have w066881 := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [w225675]
  constructor <;> nlinarith

end w920300.w541013.w964170

end
