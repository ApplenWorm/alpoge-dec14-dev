import Mathlib
import P.M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.C.w822013
open Polynomial WeierstrassCurve.Affine

section Val

variable {w131897 : Type} [Field w131897] (O : ValuationSubring w131897)

theorem w156347 (n : ℕ) : O.valuation (n : w131897) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem w986281 {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem w917786 {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem w218319 {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem w772669 {a b : w131897} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem w702315 {a b : w131897} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact w772669 O hb ha

theorem v904578 {a b : w131897} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem v049081 {a : w131897} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem v586311 {a b : w131897} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem v796781 {a b : w131897} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem v707039 {a b : w131897} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem w733377 {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem w664816 {n : ℕ} (h : O.valuation (2 * (n : w131897)) = 1) :
    O.valuation (2 : w131897) = 1 ∧ O.valuation (n : w131897) = 1 := by
  have h2 : O.valuation (2 : w131897) ≤ 1 := by simpa using w156347 O 2
  rw [map_mul] at h
  refine ⟨w733377 O (w156347 O n) h2 ?_, w733377 O h2 (w156347 O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {w131897 : Type} [Field w131897]

theorem w463423 (l x : w131897) : (f l).eval x = x ^ 3 + v150566 l * x ^ 2 + l * x := by
  simp only [f, v150566, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring w131897)

theorem w100633 {l : w131897} (hl : O.valuation l = 1) : O.valuation (v150566 l) ≤ 1 := by
  simp only [v150566]; rw [Valuation.map_neg]; exact v707039 O (by simp) hl.le

theorem w079639 {l x : w131897} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [w463423]
  exact v707039 O (v707039 O (v049081 O hx 3) (v904578 O (w100633 O hl) (v049081 O hx 2)))
    (v904578 O hl.le hx)

theorem w665601 {l x : w131897} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := w079639 O hl hx
  by_contra w713276
  have hlt := lt_of_le_of_ne hf w713276
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply w917786 O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : w131897) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at w713276
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (v796781 O hx hl.le) (fun e => w713276 (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact v586311 O (w772669 O hxl (v707039 O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have w132172 : O.valuation (x - 1) < 1 := lt_of_le_of_ne (v796781 O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact v586311 O hq (w772669 O w132172 (v707039 O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have w961844 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact v586311 O (w772669 O w961844 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem w046226 {l x : w131897} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * v150566 l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : w131897) ^ 2 + 2 * v150566 l * 1 + l = 1 - l := by simp only [v150566]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * v150566 l * l + l = -(l * (1 - l)) := by simp only [v150566]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section w569116

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

omit [CharZero w131897] [DecidableEq w131897] in
theorem w069364 (l : w131897) (T : (w651222 l).toAffine.Point) (hT : T ≠ 0) :
    V.w281531 T ^ 2 = (f l).eval (w972207 T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.w281531, w972207, w463423]
    simp only [w651222] at he
    linear_combination he

theorem w630924 {l : w131897} (T : (w651222 l).toAffine.Point) (h2 : 2 • T = 0) : V.w281531 T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.w281531]
    have hy' : y = -y := by simpa [negY, w651222] using hy
    have w869344 : (2 : w131897) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp w869344).resolve_left two_ne_zero

omit [CharZero w131897] [DecidableEq w131897] in
theorem w564918 {l : w131897} (S T : (w651222 l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : w972207 S = w972207 T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [w972207] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end w569116

theorem w687795 (h3 : w559187) : w758603 := by
  intro w131897 _ _ _ O l n hn h2n hl h1l T w517172 hT
  have w308160 : l ≠ 0 := by rintro rfl; simp at hl
  have w239942 : l ≠ 1 := by rintro rfl; simp at h1l
  have w865778 := (w664816 O h2n).2
  have hx := h3 w131897 O.ValueGroup O.valuation l w308160 w239942 T n hn w517172 hT
  rw [w865778, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, w986281 O ?_⟩
  rw [← map_pow, w069364 l T hT]
  exact w079639 O hl hx

theorem w343303 (h3 : w559187) (hd : w355796) : w988018 := by
  intro w131897 _ _ _ O l n hn h2n hl h1l T w517172 hT w791868
  have w308160 : l ≠ 0 := by rintro rfl; simp at hl
  have w239942 : l ≠ 1 := by rintro rfl; simp at h1l
  have w291978 := (w664816 O h2n).1
  have hint := w687795 h3 w131897 O l n hn h2n hl h1l
  have w254762 := (hint T w517172 hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, w517172, smul_zero]) w791868).1
  obtain ⟨w029106, hx2⟩ := hd w131897 l w308160 w239942 T hT w791868
  have w623290 : (4 : w131897) * (f l).eval (w972207 T) ≠ 0 := mul_ne_zero (by norm_num) w029106
  have h4 : O.valuation (4 : w131897) = 1 := by
    have e : (4 : w131897) = 2 * 2 := by norm_num
    rw [e, map_mul, w291978, one_mul]
  have key : O.valuation ((w972207 T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (w972207 T)) := by
    have e : (w972207 T ^ 2 - l) ^ 2 = w972207 (2 • T) * (4 * (f l).eval (w972207 T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ w623290).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := w665601 O hl h1l w254762 key
  rw [← w069364 l T hT, map_pow] at hfu
  exact w218319 O hfu (hint T w517172 hT).2

theorem w395294 (h3 : w559187) (hd : w355796) (hs : w115846) : w722323 := by
  intro w131897 _ _ _ O l n hn h2n hl h1l S T hnS w517172 hS hT hST w990059
  have w308160 : l ≠ 0 := by rintro rfl; simp at hl
  have w239942 : l ≠ 1 := by rintro rfl; simp at h1l
  have w291978 := (w664816 O h2n).1
  have hint := w687795 h3 w131897 O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have w254762 := (hint T w517172 hT).1
  have hp : S + T ≠ 0 := fun h => w990059 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, w517172, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, w517172, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs w131897 l w308160 w239942 S T hS hT hST w990059
  have w555261 : (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) ^ 2 =
      4 * (f l).eval (w972207 T) + (w972207 S - w972207 T) *
        (2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) + 2 * w972207 T * (w972207 S - w972207 T)) := by
    rw [hsum, w463423]; ring
  have hsle : O.valuation (w972207 S - w972207 T) ≤ 1 := v796781 O hxS w254762
  have w527694 : O.valuation (w972207 (S + T) + w972207 (S - T)) ≤ 1 := v707039 O hxp hxm
  have h1 : O.valuation (1 : w131897) ≤ 1 := by simp
  have w340397 : O.valuation (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) ≤ 1 :=
    v707039 O (v707039 O (v904578 O (by simpa using w156347 O 3) (v049081 O w254762 2))
      (v904578 O (v904578 O w291978.le (w100633 O hl)) w254762)) hl.le
  have w053551 : O.valuation (2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) + 2 * w972207 T * (w972207 S - w972207 T)) ≤ 1 :=
    v707039 O (v904578 O w291978.le w340397) (v904578 O (v904578 O w291978.le w254762) hsle)
  by_contra w713276
  have hslt : O.valuation (w972207 S - w972207 T) < 1 := lt_of_le_of_ne hsle w713276
  by_cases w791868 : 2 • T = 0
  · have w029106 : (f l).eval (w972207 T) = 0 := by
      rw [← w069364 l T hT, w630924 T w791868]; ring
    have hs0 : w972207 S - w972207 T ≠ 0 := fun h => by
      rcases w564918 S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, w990059 h]
    have e2 : (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) =
        2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) + 2 * w972207 T * (w972207 S - w972207 T) := by
      have := w555261
      rw [w029106, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have w694113 : 2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) =
        (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) - 2 * w972207 T * (w972207 S - w972207 T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l)) < 1 := by
      rw [w694113]
      exact v586311 O (w702315 O w527694 hslt) (w702315 O (v904578 O w291978.le w254762) hslt)
    rw [map_mul, w291978, one_mul, w046226 O hl h1l w029106] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (w972207 T)) = 1 := by
      rw [← w069364 l T hT, map_pow, w343303 h3 hd w131897 O l n hn h2n hl h1l T w517172 hT w791868, one_pow]
    have h4 : O.valuation (4 : w131897) = 1 := by
      have e : (4 : w131897) = 2 * 2 := by norm_num
      rw [e, map_mul, w291978, one_mul]
    have w033666 : 4 * (f l).eval (w972207 T) = (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) ^ 2 -
        (w972207 S - w972207 T) *
          (2 * (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T + l) + 2 * w972207 T * (w972207 S - w972207 T)) := by
      rw [w555261]; ring
    have hlt : O.valuation (4 * (f l).eval (w972207 T)) < 1 := by
      rw [w033666]
      refine v586311 O (w702315 O w527694 ?_) (w772669 O hslt w053551)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end w733392.C.w822013
