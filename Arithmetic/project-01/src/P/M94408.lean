import Mathlib
import P.M34468
import P.M92771

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

theorem w525769 (l : ℂ) (hl : IsAlgebraic ℚ l) (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    (T : (w651222 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (w404670 : T ≠ 0) :
    IsAlgebraic ℚ (w972207 T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : w972207 T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, w410659, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have w965019 : l ∈ V := w410659 (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := w410659 (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have w143865 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have w893269 : ((n : ℂ))⁻¹ ∈ V := w410659 (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, w893269⟩, by ext; simp [w143865], by ext; simp [w143865]⟩
  have w865778 : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have w013595 : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr w965019
  have h := w733392.C.w215429 ℂ V.ValueGroup V.valuation l w308160 w239942 T n hn hT w404670
  rw [w865778, one_pow, mul_one, max_eq_left w013595] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section w984841

variable (l r s m : ℂ)

theorem w665855 (x1 w838305 w862646 ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - w838305) * (t - w862646)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * w838305 + c - ε * (w838305 - r)) * (L * w862646 + c - ε * (w862646 - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, w846707⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [w846707]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - w838305) * (t0 - w862646) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (w698407 : ∀ x : ℂ, x ^ 3 + v150566 l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * v150566 l * r + l = 0) (hm : m ^ 2 = r - s)

include w698407 in
theorem w170891 {x y : ℂ} (h : (w651222 l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [w651222] at h
  rw [← w698407]; linear_combination h

include w698407 hd hm in
theorem w380622 {x y : ℂ} (h : (w651222 l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := w170891 l r s w698407 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (w258198 l r h).2
  apply this
  simp only [v150566] at hd
  linear_combination hd

def w021156 : (w651222 l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include w698407 hd hm in
theorem w436866 (P Q : (w651222 l).toAffine.Point) :
    w021156 l r m (P + Q) = w021156 l r m P * w021156 l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show w021156 l r m (0 + Q) = w021156 l r m 0 * w021156 l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show w021156 l r m (_ + 0) = _ * w021156 l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := w380622 l r s m w698407 hd hm h₁ m rfl
  have n1 := w380622 l r s m w698407 hd hm h₁ (-m) hm'
  have d2 := w380622 l r s m w698407 hd hm h₂ m rfl
  have w570428 := w380622 l r s m w698407 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (w651222 l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, w651222, zero_mul, sub_zero] at hy
    subst hy
    simp only [w021156]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := w380622 l r s m w698407 hd hm h3 m rfl
    have w074350 := w380622 l r s m w698407 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (w651222 l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (w651222 l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [w021156]
    generalize (w651222 l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 w074350 hQ hy2 ⊢
    have w722886 : (w651222 l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((w651222 l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [w651222]; ring
    rw [w722886] at d3 w074350 ⊢
    generalize (w651222 l).toAffine.addX x₁ x₂ L = x₃ at d3 w074350 hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, w651222, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← w698407]
      linear_combination this
    have Pm := w665855 r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have w728383 := w665855 r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - w728383

include w698407 hd hm in
theorem w544551 (P : (w651222 l).toAffine.Point) (n : ℕ) :
    w021156 l r m (n • P) = w021156 l r m P ^ n := by
  induction n with
  | zero => simp [w021156]
  | succ k ih => rw [succ_nsmul, w436866 l r s m w698407 hd hm, ih, pow_succ]

include w698407 hd hm in
theorem w423392 (hm0 : m ≠ 0) (w960052 : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (w033726 : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (w651222 l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (w651222 l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (w651222 l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have w517172 := addOrderOf_nsmul_eq_zero (Point.some x y h : (w651222 l).toAffine.Point)
  have hc := w544551 l r s m w698407 hd hm (Point.some x y h) n
  rw [w517172] at hc
  simp only [w021156] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have w110546 := w380622 l r s m w698407 hd hm h m rfl
  have hn1 := w380622 l r s m w698407 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := w170891 l r s w698407 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at w110546 he
    have : y = 0 := by simpa using he
    apply w110546; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq w110546] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at w110546 hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff w110546, sub_mul, div_mul_cancel₀ _ w110546, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff w110546, add_mul, div_mul_cancel₀ _ w110546, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have w500833 : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have w630299 : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp w960052
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem w630299 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp w033726
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [w500833]; exact mul_mem w630299 (sub_mem hxa hra)

end w984841

end

end w733392.w556726.w772494

namespace w733392.w556726

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.w556726.w772494

theorem w755078 : w733392.w556726.U.w914023 := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have w824927 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have w084031 : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases w308160 : l = 0
  · subst w308160
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact w423392 0 0 1 Complex.I (fun z => by simp only [v150566]; ring) (by simp [v150566])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI w824927 w084031 x y h hT
  by_cases w239942 : l = 1
  · subst w239942
    exact w423392 1 1 0 1 (fun z => by simp only [v150566]; ring) (by simp only [v150566]; norm_num)
      (by norm_num) one_ne_zero w824927 w084031 w824927 x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (w651222 l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := w525769 l hl w308160 w239942 (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [w651222] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + v150566 l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have w403622 := (mem l).mp hl
    have w158765 : v150566 l ∈ algebraicClosure ℚ ℂ := by
      simp only [v150566]; exact neg_mem (add_mem (one_mem _) w403622)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem w158765 (pow_mem hxA 2))) (mul_mem w403622 hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end w733392.w556726
