import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w935383

open scoped ComplexConjugate
open w772194 (v506607 w142498 w292380)

theorem w028071 (X U V t : ℝ) (ht : 0 < t) (w810361 : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem w841598 {n : ℕ} (v a : v506607 n) (r : ℝ) :
    v908891 v (r • a) = (r : ℂ) * v908891 v a := by
  unfold v908891
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem w584610 {n : ℕ} (v : v506607 n) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w724683 {n : ℕ} (v a : v506607 n) : ‖v908891 v a‖ ^ 2 ≤ w142498 v * w142498 a := by
  have h1 : ‖v908891 v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold v908891
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖v908891 v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ w142498 v * w142498 a := h2

theorem w351511 (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end w935383

theorem w935383 : w673661 := by
  intro w432289 n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open w935383 in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have w754727 : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have w354342 : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have w286148 : ‖v908891 v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖v908891 v a‖ := by
    rw [w439130.w705092.v651840.w935383.w841598, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * w772194.w292380 ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with w730890
  set Λ := w772194.w292380 ψ y a
  set lt := w772194.w292380 τ y a
  set r := w302613 τ y a
  set P := v908891 v a
  refine ⟨fun hA hQ hP => ?_, fun hlt w128574 => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with w880091
    have w795422 := w439130.w705092.v651840.w935383.w351511 b r
    have w168253 : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : w316019 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold w316019
      rw [w354342]
      ring
    have hD : Q * E ≤ w316019 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [w880091]; ring
      rw [e1]
      nlinarith
    have w133356 : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left w754727 (mul_nonneg w133356 hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := w439130.w705092.v651840.w935383.w028071
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [w286148]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (w316019 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : w316019 τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold w316019
      simp
      rfl
    have ha := w439130.w705092.v651840.w935383.w584610 a
    have w573381 := w439130.w705092.v651840.w935383.w584610 v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * w772194.w142498 a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * w772194.w142498 a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * w772194.w142498 a * E) * (ε * w772194.w142498 v * Real.exp (-f)) := by
      have hcs := w439130.w705092.v651840.w935383.w724683 v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (w772194.w142498 v * w772194.w142498 a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (w772194.w142498 a * w772194.w142498 v * E) * E := by ring
        _ ≤ (w772194.w142498 a * w772194.w142498 v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left w128574 (by positivity)
        _ = (ε * w772194.w142498 a * E) * (ε * w772194.w142498 v * Real.exp (-f)) := by ring
    have h2 := w439130.w705092.v651840.w935383.w028071
      (E * ‖P‖) (ε * w772194.w142498 a * E) (ε * w772194.w142498 v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [w286148, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * w772194.w142498 a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (w772194.w142498 a * E) +
        ε * (w772194.w142498 v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * w772194.w142498 a * E) +
        ε * w772194.w142498 a * E + ε * w772194.w142498 v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end w439130.w705092.v651840
