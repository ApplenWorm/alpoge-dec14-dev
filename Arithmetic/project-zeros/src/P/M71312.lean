module
public import P.M83858

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace w920300.Filter.w674175

theorem w795412 (v : Fin 3) : 0 < v599770 v * A v := by
  fin_cases v <;> norm_num [v599770, A]

theorem w662414 (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (w795412 v)

theorem w461367 (v : Fin 3) : la v ^ 2 = v599770 v * A v := Real.sq_sqrt (w795412 v).le

theorem w481183 : det = 4 / 125 := by norm_num [det, w181017, w416749, w302917]

theorem v009412 : 0 < det := by rw [w481183]; norm_num

theorem w458356 : Real.sqrt det ^ 2 = det := Real.sq_sqrt v009412.le

theorem v232785 : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, w481183]; norm_num [A]

theorem w714864 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) : w439279 t t = v599770 v * A v := by
  fin_cases v <;> simp [v253188] at h <;> subst h <;> norm_num [w439279, v599770, A, w181017, w416749, w302917]

theorem w378141 : w302917 = v599770 2 * A 2 := by norm_num [w302917, v599770, A]

theorem w063691 : v514491 0 = C ((w181017 + w416749 * (-1)) / la 0) + C ((w416749 + w302917 * (-1)) / la 0) * X := by
  simp [v514491, v253188]

theorem w966899 : v514491 1 = C ((w181017 + w416749 * (-2)) / la 1) + C ((w416749 + w302917 * (-2)) / la 1) * X := by
  simp [v514491, v253188]

theorem w054488 : v514491 2 = C (w416749 / la 2) + C (w302917 / la 2) * X := by
  simp [v514491, v253188]

theorem w916803 : v056575 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [v056575, v253188]

theorem w392380 : v056575 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [v056575, v253188]

theorem w806910 : v056575 2 = C (Real.sqrt det / la 2) := by
  simp [v056575, v253188]

theorem w487586 {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem w788490 {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem w123885 (v : Fin 3) (σ τ : ℝ) :
    w439279 σ τ = (v514491 v).eval σ * (v514491 v).eval τ + (v056575 v).eval σ * (v056575 v).eval τ := by
  fin_cases v
  · show w439279 σ τ = (v514491 0).eval σ * (v514491 0).eval τ + (v056575 0).eval σ * (v056575 0).eval τ
    rw [w063691, w916803]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine w487586 (w662414 0).ne' (w461367 0) w458356 ?_
    rw [w481183]; norm_num [w439279, v599770, A, w181017, w416749, w302917]; ring
  · show w439279 σ τ = (v514491 1).eval σ * (v514491 1).eval τ + (v056575 1).eval σ * (v056575 1).eval τ
    rw [w966899, w392380]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine w487586 (w662414 1).ne' (w461367 1) w458356 ?_
    rw [w481183]; norm_num [w439279, v599770, A, w181017, w416749, w302917]; ring
  · show w439279 σ τ = (v514491 2).eval σ * (v514491 2).eval τ + (v056575 2).eval σ * (v056575 2).eval τ
    rw [w054488, w806910]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine w788490 (w662414 2).ne' (w461367 2) w458356 ?_
    rw [w481183]; norm_num [w439279, v599770, A, w181017, w416749, w302917]; ring

theorem w824299 {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem w473052 (σ τ : ℝ) : ∑ v, v599770 v * ((v514491 v).eval σ * (v514491 v).eval τ) = w439279 σ τ := by
  rw [Fin.sum_univ_three, w063691, w966899, w054488]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [w824299 (w662414 0).ne' (w461367 0), w824299 (w662414 1).ne' (w461367 1),
    w824299 (w662414 2).ne' (w461367 2)]
  norm_num [w439279, v599770, A, w181017, w416749, w302917]
  ring

end w920300.Filter.w674175
