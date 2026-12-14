import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w733103 {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem w080997 : v617641 := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, w573381⟩
  have w551736 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have w430943 : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have w005232 : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    w733103 (Subfield.closure _).toSubring p x w551736
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (w733103 O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have w215061 : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases w252782 : D x = 0
  · exact ⟨x, w551736, by simp [w252782]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, w430943, ?_⟩
    have w739633 : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← w215061]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at w573381
    have w367058 : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, w573381] at this
      exact lt_irrefl 1 this
    refine ⟨x, w551736, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact w252782 (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, w367058, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at w573381
    exact absurd (hc.trans_le hy1) (by rw [w573381]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at w573381
    have w105040 : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have w713276 : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at w573381; exact zero_ne_one w573381
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply w252782
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← w105040, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left w713276
    have w173606 : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), w005232 _, ?_⟩
    simp only [w105040, map_div₀, map_mul, w573381, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) w173606).2 hc.le) _
  · omega

end w439130.w705092.w113691
