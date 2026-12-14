import Mathlib
import P.M62824
import P.M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w213485

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

theorem v294300 (l : w131897) {x y : w131897} (h : (w651222 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + v150566 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [w651222] at e
  linear_combination e

theorem w668022 (l x y : w131897) : (w651222 l).toAffine.negY x y = -y := by
  simp [negY, w651222]

theorem w117503 (l x : w131897) : (f l).eval x = x ^ 3 + v150566 l * x ^ 2 + l * x := by
  simp [f, v150566]
  ring

theorem w025846 (l : w131897) (T : (w651222 l).toAffine.Point) : w972207 (-T) = w972207 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem w058541 (l : w131897) : w972207 (0 : (w651222 l).toAffine.Point) = 0 := rfl

theorem v908891 (l w394176 w597710 w124289 w915658 : w131897) (hS : (w651222 l).toAffine.Nonsingular w394176 w597710)
    (hT : (w651222 l).toAffine.Nonsingular w124289 w915658) (hx : w394176 ≠ w124289) :
    w972207 (Point.some w394176 w597710 hS + Point.some w124289 w915658 hT) * (w394176 - w124289) ^ 2 =
      (w597710 - w915658) ^ 2 - (v150566 l + w394176 + w124289) * (w394176 - w124289) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : w394176 - w124289 ≠ 0 := sub_ne_zero.mpr hx
  simp only [w972207, addX, slope_of_X_ne hx]
  simp only [w651222]
  field_simp
  ring

theorem w098123 (c u v : w131897) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end w733392.C.w213485

namespace w733392.C.w213485

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

theorem w394196 (l w394176 w597710 w124289 w915658 : w131897) (hS : (w651222 l).toAffine.Nonsingular w394176 w597710)
    (hT : (w651222 l).toAffine.Nonsingular w124289 w915658) (hx : w394176 ≠ w124289) :
    w972207 (Point.some w394176 w597710 hS - Point.some w124289 w915658 hT) * (w394176 - w124289) ^ 2 =
      (w597710 + w915658) ^ 2 - (v150566 l + w394176 + w124289) * (w394176 - w124289) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, v908891 l w394176 w597710 w124289 _ hS _ hx, w668022]
  ring

theorem w058480 (l : w131897) (S T : (w651222 l).toAffine.Point) (hS0 : S ≠ 0) (w404670 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : w972207 S ≠ w972207 T := by
  rcases S with _ | ⟨w394176, w597710, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨w124289, w915658, hT⟩
  · exact absurd rfl w404670
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem w004896 (l : w131897) (S T : (w651222 l).toAffine.Point) (hS0 : S ≠ 0) (w404670 : T ≠ 0)
    (hx : w972207 S ≠ w972207 T) :
    w972207 (S + T) * w972207 (S - T) * (w972207 S - w972207 T) ^ 2 = (w972207 S * w972207 T - l) ^ 2 ∧
      (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) ^ 2 =
        2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T := by
  rcases S with _ | ⟨w394176, w597710, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨w124289, w915658, hT⟩
  · exact absurd rfl w404670
  have hx' : w394176 ≠ w124289 := hx
  have hP := v908891 l w394176 w597710 w124289 w915658 hS hT hx'
  have hM := w394196 l w394176 w597710 w124289 w915658 hS hT hx'
  have w459056 := v294300 l hS
  have eT := v294300 l hT
  have w344415 : (w394176 - w124289) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (w394176 - w124289) ^ 2 = (w394176 * w124289 - l) ^ 2 ∧ (_ + _) * (w394176 - w124289) ^ 2 =
    2 * (w394176 + w124289) * (w394176 * w124289 + l) + 4 * v150566 l * w394176 * w124289
  constructor
  · apply mul_right_cancel₀ w344415
    linear_combination (w972207 (Point.some w394176 w597710 hS - Point.some w124289 w915658 hT) * (w394176 - w124289) ^ 2) * hP +
      ((w597710 - w915658) ^ 2 - (v150566 l + w394176 + w124289) * (w394176 - w124289) ^ 2) * hM +
      ((w597710 ^ 2 - w915658 ^ 2 + (w394176 ^ 3 + v150566 l * w394176 ^ 2 + l * w394176) - (w124289 ^ 3 + v150566 l * w124289 ^ 2 + l * w124289)) -
        2 * (v150566 l + w394176 + w124289) * (w394176 - w124289) ^ 2) * w459056 +
      (-(w597710 ^ 2 - w915658 ^ 2 + (w394176 ^ 3 + v150566 l * w394176 ^ 2 + l * w394176) - (w124289 ^ 3 + v150566 l * w124289 ^ 2 + l * w124289)) -
        2 * (v150566 l + w394176 + w124289) * (w394176 - w124289) ^ 2) * eT
  · linear_combination hP + hM + 2 * w459056 + 2 * eT

theorem w221030 (l : w131897) (T : (w651222 l).toAffine.Point) (w404670 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (w972207 T) ≠ 0 ∧ 4 * (f l).eval (w972207 T) ≠ 0 ∧
      w972207 (T + T) = (w972207 T ^ 2 - l) ^ 2 / (4 * (f l).eval (w972207 T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl w404670
  have hy : y ≠ (w651222 l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := w668022 l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := v294300 l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [w117503]; linear_combination (-4) * e
  have w623290 : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => w623290 (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), w623290, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (w651222 l).toAffine.slope x x y y with w842274
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * v150566 l * x + l := by
    rw [w842274, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [w651222]
  rw [eq_div_iff w623290, w117503]
  simp only [addX, w651222]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * v150566 l * x + l)) * hL - 4 * L ^ 2 * e

theorem w199614 (l : w131897) (hl : l ≠ 0) (T : (w651222 l).toAffine.Point) (w404670 : T ≠ 0)
    (w706548 : T ≠ v994369 l hl) : w972207 (T + v994369 l hl) = l / w972207 T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl w404670
  have e := v294300 l h
  have hx : x ≠ 0 := by
    intro hx0
    apply w706548
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [v994369, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show w972207 (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (w651222 l).toAffine.slope x 0 y 0 with w842274
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [w842274, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, w651222]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem w208940 (l x : w131897) :
    2 * (x + x) * (x * x + l) + 4 * v150566 l * x * x = 4 * (f l).eval x := by
  rw [w117503]; ring

theorem w619079 (c b s2 u v : w131897) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [w098123, h1, h2]

theorem w346318 [CharZero w131897] (l : w131897) (T : (w651222 l).toAffine.Point) (w404670 : T ≠ 0)
    (hc : w972207 T * w972207 T ≠ l) :
    (T + T ≠ 0 → w972207 (T + T) ≠ 0) ∧
      (w972207 T * w972207 T - l) ^ 2 * (w972207 (T + T))⁻¹ = 4 * (f l).eval (w972207 T) := by
  have w009678 : (w972207 T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, w058541, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl w404670
    have hy : y = (w651222 l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [w668022] at hy
    have hy0 : y = 0 := by
      have : (2 : w131897) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := v294300 l h
    show 0 = 4 * (f l).eval x
    rw [w117503]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, w623290, hx2⟩ := w221030 l T w404670 h2
    have w713276 : w972207 (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero w009678 w623290
    refine ⟨fun _ => w713276, ?_⟩
    rw [hx2, inv_div, show (w972207 T * w972207 T - l) ^ 2 = (w972207 T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ w009678]

end

end w733392.C.w213485

namespace w733392.C

open Polynomial WeierstrassCurve.Affine

theorem w952544 : w115846 := by
  intro w131897 _ _ _ l _ _ S T hS0 w404670 h1 h2
  exact w213485.w004896 l S T hS0 w404670 (w213485.w058480 l S T hS0 w404670 h1 h2)

theorem w340488 : w928075 := by
  intro w131897 _ l w394176 w124289
  simp [f, v150566]
  ring

theorem w307038 : w355796 := by
  intro w131897 _ _ _ l _ _ T w404670 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := w213485.w221030 l T w404670 h2
  exact ⟨hf, hx⟩

theorem w633195 : w766405 := by
  intro w131897 _ _ _ l hl _ T w404670 w706548
  exact w213485.w199614 l hl T w404670 w706548

theorem w446739 : w345413 := by
  intro w131897 _ _ _ l _ _ S T hS0 w404670 hc
  by_cases hx : w972207 S = w972207 T
  · rcases S with _ | ⟨w394176, w597710, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨w124289, w915658, hT⟩
    · exact absurd rfl w404670
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨w713276, hmul⟩ := w213485.w346318 l _ w404670 hc
      rw [sub_self, w213485.w058541, inv_zero]
      refine ⟨w713276, fun h' => absurd rfl h', w213485.w619079 _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, w213485.w208940]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [w213485.w025846] at hc
      obtain ⟨w713276, hmul⟩ := w213485.w346318 l _ w404670 hc
      rw [neg_add_cancel, show -Point.some w124289 w915658 hT - Point.some w124289 w915658 hT =
        -(Point.some w124289 w915658 hT + Point.some w124289 w915658 hT) by abel]
      simp only [w213485.w025846, w213485.w058541, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => w713276 (fun h2 => h' (by rw [h2, neg_zero])),
        w213485.w619079 _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, w213485.w208940]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := w213485.w004896 l S T hS0 w404670 hx
    have hc0 : (w972207 S * w972207 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (w972207 S - w972207 T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : w972207 (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : w972207 (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, w213485.w619079 _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end w733392.C
