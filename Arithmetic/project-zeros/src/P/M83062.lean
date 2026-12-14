module

public import P.M97387
public import P.M82560
public import P.M95018
public import P.M76954
public import P.M04222
public import P.M02714
import P.M25131

@[expose] public section

noncomputable section

namespace w920300.w196431.w135900

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431 w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w655018 (h : v166225 L) {x : w142571 v642603} (hx : x.v818032) : (h.W.F x).w219048 = h.W.F x := by
  rw [w560912.w219048, (h.W.w292090 hx).1, neg_zero, w560912.w352774]

private theorem w119652 (h : v166225 L) (p : v921748 L) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032)
    (w339905 : w560912.w880964 (h.W.F x) (h.W.F x')) (n : (h.v485645 p).T.tow738040.X) (hn : (h.v485645 p).w907786 n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.v485645 p).b (h.W.F x) n + (h.v485645 p).b (h.W.F x') n) ≤ dist n v887503.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have w218222 : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := w098175 (show y ⊞₂ y' = 0 from w339905)
  have hxs : (x.v563462 ξ).v818032 := w982588.scale hx w218222
  have hxs' : (x'.v563462 ξ).v818032 := w982588.scale hx' w218222
  have hs : h.W.F (x.v563462 ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.v563462 ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.w153343 p hxs hxs'
  rw [w655018 h hxs, w655018 h hxs', hs, hs', w903466.v039638, hd] at iso
  have hc : (ξ • y).w219048 = ξ • y := by rw [← hs]; exact w655018 h hxs
  have hc' : (ξ • y').w219048 = ξ • y' := by rw [← hs']; exact w655018 h hxs'
  have B := ((h.v485645 p).w429547 (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.v485645 p).w429547 (ξ • y') (ξ • y')).2 n hn
  rw [hc, w889675] at B
  rw [hc', w889675, hr] at B'
  have e := (h.v485645 p).w110835 ξ 0 y n
  have e' := (h.v485645 p).w110835 ξ 0 y' n
  rw [w560912.w352774] at e e'
  rw [e] at B
  rw [e'] at B'
  have w881442 := dist_triangle_left ((h.v485645 p).v885041 (ξ • y)) ((h.v485645 p).v885041 (ξ • y')) n
  rw [iso] at w881442
  have hr0 : 0 ≤ w225675 y := w603083 y
  have ha := dist_nonneg (x := n) (y := (h.v485645 p).v885041 (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.v485645 p).v885041 (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.v485645 p).v885041 (ξ • y)) - dist n ((h.v485645 p).v885041 (ξ • y'))),
    mul_nonneg w218222.le hr0, mul_le_mul w881442 w881442 (by positivity) (by positivity)]

theorem w619623 (h : v166225 L) (p : v921748 L) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032)
    (w339905 : w560912.w880964 (h.W.F x) (h.W.F x')) (n : (h.v485645 p).T.tow738040.X) (hn : (h.v485645 p).w907786 n = 0) :
    (h.v485645 p).b (h.W.F x) n + (h.v485645 p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.v485645 p).b (h.W.F x) n + (h.v485645 p).b (h.W.F x') n with w039754
  set N := dist n v887503.o ^ 2 with hN
  have w595136 : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with w705032
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := w119652 h p hx hx' w339905 n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end w920300.w196431.w135900
