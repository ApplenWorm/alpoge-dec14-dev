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
    w633124 (N.v688623 fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, w044520, w112245, hlt⟩ := N.w931247 (Fact.out : p.Prime).ne_zero j
  let S : w072085.w342987 M := ⟨N.up, N.w807418, y, G, 1 / (p : ℝ) ^ j,
    fun a => w322504.w347271 N.w224517 (w523976 a), fun i => by rw [w112245 i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.w807418.step b) :=
        N.w224517.w497637 _
      refine w322504.w481802 (iSup₂_le fun b hb => N.w807418.anti hb.le) ?_
      linarith [w322504.w472516 c,
        w322504.w472516 (w322504.w347271 N.w224517 (w523976 (i / (p : ℝ) ^ j)))]⟩
  rw [w915879] at fix
  intro β
  have h : (y.step β).v945542 (G.v688623 (w615494 (w702044 p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.w161648 p rfl w523976 (v := (1, 1)) (by simp) (fun e T => by
      have := w956726.w725376 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.w807418) (1 : w702044 p)
      rwa [w956726.w348066, one_pow, fix, w956726.w096079 T] at this) i β
  rwa [w044520, mul_one_div] at h
private theorem w266286 (D : ℕ) {t : (w702044 p)ˣ} (ht : t ≠ 1) :
    w623087 ((p : ℝ≥0) ^ D • w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p))
      (w287216 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w459173 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have w483687 : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, w044520, w112245, hlt⟩ := N.w931247 hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).v189190 1 0 one_pos, fun a => by simp⟩
  have fib := w956726.w898538 G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [w044520, hb, Int.ceil_intCast, w560912.w927538 w459173, w483687]
      exact (w161648 w523976 fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, w816164.w808315, w044520]; simp)
  rw [w915879, ← w956726.w348066]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [w769543]
  · refine (w956726.w371053 (a' := w956726.v836415 G) (b' := b) (c' := w956726.w517423 G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [w560912.w927538 w459173, w956726.w693275, w112245, w483687]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact w560912.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [w560912.w927538 w459173, w956726.w450662, hlt, sub_zero, w483687]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, w440119, hb]
      exact v747052.Sub.w316784 _ (w560912.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((w956726.w371053 (a := w956726.v836415 G) (b := b)
      (c := w956726.w517423 G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (w560912.anti _ (by linarith)))
    · rw [fib, w440119, hb]
      exact v747052.Sub.w316784 _ (w560912.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [w560912.w927538 w459173, w956726.w693275, w112245, w483687, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact w560912.anti _ (Int.le_ceil r)
    · rw [w560912.w927538 w459173, w956726.w450662, hlt, w483687]
      exact iSup₂_le fun c hc => N.w807418.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem w886048 (D : ℕ) (t : (w702044 p)ˣ) :
    w623087 (w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p)) (w287216 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact w623087.v419109 y (by positivity)
  have w459173 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := w266286 w523976 fix D ht
  refine w623087.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [w769543, w560912.w927538 w459173, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end w357961.w560388
