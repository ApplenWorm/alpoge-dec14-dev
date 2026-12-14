import P.M18618
import P.M65945
import P.M99878
import P.M10674
import P.M03765

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace v646900
theorem w235173 {L : Type*} [w694147 L] (u w : w560912 L) : (u ⊞₂ w).w219048 = u.w219048 ⊞₂ w.w219048 := by
  symm
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w054164 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)
theorem w918746 {x x' : w560912 𝔏} {c : ℝ} (h : v.b x' (v.v885041 x) - w530770 x.w219048 x'.w219048 ≤ c)
    (h' : v.b x (v.v885041 x') - w530770 x'.w219048 x.w219048 ≤ c) :
    dist x.w219048 x'.w219048 ^ 2 - 6 * c - 4 * (w225675 x.w219048 * √c) ≤ dist (v.v885041 x) (v.v885041 x') ^ 2 := by
  have short : ∀ y z, dist (v.v885041 y) (v.v885041 z) ≤ dist y.w219048 z.w219048 := fun y z => (v.w453492 y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').w219048 = x.w219048 ⊞₂ (2 : ℝ≥0) • x'.w219048 := by rw [w235173, w560912.w500733]
  have w830730 : w530770 x.w219048 x'.w219048 + 2 * w225675 x'.w219048 ^ 2 ≤ w530770 x'.w219048 (x.w219048 ⊞₂ (2 : ℝ≥0) • x'.w219048) := by
    have := w828581 x'.w219048 x.w219048 ((2 : ℝ≥0) • x'.w219048)
    rwa [w659468, w206583, w044525, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.v885041 (x ⊞₂ x')) (v.v885041 x) ≤ w225675 x'.w219048 := E.v307400.w458089 v x x'
  have d₁₂ : dist (v.v885041 (x ⊞₂ x')) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ w225675 x'.w219048 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.w219048 = x'.w219048 ⊞₂ x'.w219048 := by
      simpa only [one_smul, one_add_one_eq_two] using (w224828 1 1 x'.w219048).symm
    rw [two, w235173, e]
    simpa only [dist_self, zero_add, w809199] using w933315 x.w219048 x'.w219048 x.w219048 (x'.w219048 ⊞₂ x'.w219048)
  have w257801 : w225675 x'.w219048 ^ 2 - 2 * (c / 2) ≤ (dist (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine w054164 ?_
    have w994276 := (abs_le.1 (E.v307400.w569390 v x' (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.w429547 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have w305471 : dist (v.v885041 (x ⊞₂ x')) (mid (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((w283495 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have w278090 : w225675 x.w219048 ^ 2 - 2 * (c + w225675 x.w219048 * √c) ≤
      dist (v.v885041 x') (mid (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine w054164 ?_
    have w994276 := (abs_le.1 (E.v307400.w569390 v x (v.v885041 x') (v.v885041 (x ⊞₂ x')))).1
    have low := (v.w429547 x (x ⊞₂ x')).1
    have sup := w828581 x.w219048 x.w219048 x'.w219048
    have w881442 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.v885041 x') (v.v885041 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl w305471)) (w603083 x.w219048)
    rw [w235173] at low
    rw [w206583] at sup
    rw [w044525] at h'
    linarith
  have side : dist (v.v885041 x') (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ w225675 x.w219048 ^ 2 + w225675 x'.w219048 ^ 2 + 2 * w530770 x.w219048 x'.w219048 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, v758105, w909958, w889675, w659468, NNReal.coe_ofNat]
    linarith
  have cn := w283495 (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) (v.v885041 x')
  rw [v758105, dist_comm]
  linarith
end v646900

theorem w240976 : w797978 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.w429547 x x').1) (w044525 x.w219048 x'.w219048 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).w219048 = mid x.w219048 x'.w219048 := by
    rw [w560912.w500733, v646900.w235173, w275544, one_div]
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.v885041 x) ≤ 1 / 2 * dist x.w219048 x'.w219048 := by
    refine (v.w453492 _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, w525881 _ _ w755921]
  have d₂ : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.v885041 x') ≤ (1 - 1 / 2) * dist x.w219048 x'.w219048 := by
    refine (v.w453492 _ _).1.trans_eq ?_
    rw [mean, mid, w038080 _ _ w755921]
  have w305471 : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.v885041 x) (v.v885041 x')) ≤ √(2 * c + w225675 x.w219048 * √c) := by
    refine Real.le_sqrt_of_sq_le ((w283495 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := v646900.w918746 v h h'
    linarith
  have w075877 := v.w144505 T (v.v885041 x) (v.v885041 x') _ w755921
  have w994276 := (abs_le.1 (E.v307400.w569390 v T (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.v885041 x) (v.v885041 x')))).1
  have := mul_le_mul_of_nonneg_left w305471 (w603083 T.w219048)
  rw [mid] at w994276 this
  linarith

end w439130.w906888.w682013
