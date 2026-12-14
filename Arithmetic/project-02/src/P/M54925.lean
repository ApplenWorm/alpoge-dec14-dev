module

public import P.M39365
public import P.M30832
public import P.M81604
import P.M45267
import P.M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701 w357961.w904492
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M} {y : M.F}

def w915879 (N : w816164 M) (y : M.F) (s : OnePoint (w702044 p)) : M.F := w926984 p (w592841 p) (w741632 N.up y N.w807418) s

variable (w523976 : ∀ a, N.up.v008408 {a} = 0) (fix : w915879 N y (1 : w702044 p) = y)
include w523976 fix

theorem w161648 (j i : ℕ) :
    w633124 (N.v688623 fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.w931247 (Fact.out : p.Prime).ne_zero j
  have compl := fun a => w322504.w347271 N.w224517 (w523976 a)
  have w815567 : ∀ l : ℤ, G.v269580 l = N.w807418.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine w322504.w481802 ((lt l).trans_le (iSup₂_le fun b hb => N.w807418.anti (le_of_lt hb))) ?_
    linarith [w322504.w472516 (compl (l / (p : ℝ) ^ j)), w322504.w472516 (ge l ▸ G.v538817 l)]
  let S : w072085.w342987 M := ⟨N.up, N.w807418, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [w815567, mul_one_div]⟩
  have fixed : ∀ e, S.v414455 (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := w956726.w725376 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.w807418)
      (1 : w702044 p)
    rwa [w956726.w096079, w956726.w348066, one_pow, show w926984 p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.w161648 p rfl w523976 (v := (1, 1)) (by simp) fixed i β

private theorem w266286 (D : ℕ) {t : (w702044 p)ˣ} (ht : t ≠ 1) :
    w623087 ((p : ℝ≥0) ^ D • w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p)) (w287216 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.w931247 hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [w560912.w927538 hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).v189190 1 0 one_pos
  have w246145 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, w072085.w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 (w702044 p) (-1) (-1) n)) := fun n l => by
    simp only [w246145, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact w161648 w523976 fix D n _
  have fib : w926984 p (w592841 p) (w741632 (w956726.v836415 G) b (w956726.w517423 G)) (t : w702044 p) = w610807 (N.tor p D t)⁻¹ b :=
    w956726.w898538 G (fun a => by rw [w246145, w246145, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.w808315, fn, Units.val_inv_eq_inv_val])
  rw [w915879, ← w956726.w348066]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (w956726.w371053 (a' := w956726.v836415 G) (b' := b) (c' := w956726.w517423 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, w956726.w693275, ge]
      exact anti _ (ceil r)
    · rw [step, w246145]
      exact anti _ (ceil r)
    · rw [step, w956726.w450662, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, w440119, w769543, w246145, step]
      exact v747052.Sub.w316784 _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((w956726.w371053 (a := w956726.v836415 G) (b := b) (c := w956726.w517423 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (w560912.anti _ (by linarith)))
    · rw [fib, w440119, w769543, w246145, step]
      exact v747052.Sub.w316784 _ (anti _ (ceil a))
    · rw [step, w956726.w693275, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, w246145, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, w956726.w450662, lt]
      refine iSup₂_le fun c hc => N.w807418.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem w886048 (D : ℕ) (t : (w702044 p)ˣ) :
    w623087 (w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p)) (w287216 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact w623087.v419109 y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := w266286 w523976 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [w769543, w560912.w927538 hΛ, w560912.w927538 hΛ, up] at this
    exact this.trans (v747052.Sub.w316784 _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [w769543, w560912.w927538 hΛ, w560912.w927538 hΛ, up] at this
    exact this.trans (w560912.anti _ (down a))

end w357961.w560388
