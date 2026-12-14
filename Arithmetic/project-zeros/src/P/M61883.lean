module

public import P.M18644
public import P.M44548
public import P.M54925
public import P.M45267
public import P.M16723
public import P.M78807
public import P.M41338

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w647296
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w216052 (w523976 : ∀ a, N.up.v008408 {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, w633124 (N.v688623 fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (w702044 p)ˣ) (ht : (t : w702044 p) ^ p ^ D ≠ 1) :
    w357961.w560388.w623087 (w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p)) (w287216 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have w437587 : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have w837239 : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have w951818 : (0 : ℝ) < Λ := by rw [w837239]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, w044520, w112245, hlt⟩ := N.w931247 hp D
  set b : M.F := w398523.w390207 0 (Λ • y) with w860044
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [w860044, w398523.w100375, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => w560912.w927538 w437587 y a
  have low : ∀ n, w072085.w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 (w702044 p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).v945542 (G.v688623 (w615494 (w702044 p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [w044520, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← w837239]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have w846707 : (t : w702044 p) ≠ 0 := t.ne_zero
  have w038255 : (t : w702044 p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.v688623 fun H => (t : w702044 p)⁻¹ ^ H := by
    rw [w044520, ← map_inv, w816164.w808315]
    simp only [Units.val_inv_eq_inv_val]
  have w423081 := w956726.w898538 G hint low w846707 w038255 hu
  have w387345 := w956726.w348066 N.up y N.w807418 D (t : w702044 p)
  have w665068 : ∀ r, (Λ • N.up).step r ≤ (w956726.v836415 G).step (r - 1) := fun r => by
    rw [w956726.w693275, w112245, w560912.w927538 w437587, ← w837239]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ w951818.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have w718892 : ∀ r, (w956726.v836415 G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [w956726.w693275, w112245, w560912.w927538 w437587, ← w837239, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) w951818.le)
  have w776011 : ∀ r, (Λ • N.w807418).step r ≤ (w956726.w517423 G).step (r - 0) := fun r => by
    rw [w956726.w450662, hlt, w560912.w927538 w437587, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.w807418.step b) (r / Λ) ?_ le_rfl
    rw [← w837239, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right w951818]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have w426179 : ∀ r, (w956726.w517423 G).step r ≤ (Λ • N.w807418).step (r - 1) := fun r => by
    rw [w956726.w450662, hlt, w560912.w927538 w437587]
    refine iSup₂_le fun c hc => N.w807418.anti ?_
    rw [← w837239, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ w951818.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have w223984 : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have w253539 : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have w459039 := w956726.w371053 w665068 w223984 w776011 ((t : w702044 p) : OnePoint (w702044 p))
  have w367924 := w956726.w371053 w718892 w253539 w426179 ((t : w702044 p) : OnePoint (w702044 p))
  rw [w387345, w423081] at w459039 w367924
  have hW : ∀ a, (w915879 N y ((t : w702044 p) ^ p ^ D : w702044 p)).step a =
      ((Λ : ℝ≥0) • w926984 p (w592841 p) (w741632 N.up y N.w807418) ((t : w702044 p) ^ p ^ D : w702044 p)).step (Λ * a) := by
    intro a
    rw [w560912.w927538 w437587, mul_div_cancel_left₀ _ w951818.ne']
    rfl
  have hV : ∀ a, (w287216 (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).v945542 ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [w769543, hsy, mul_div_cancel_left₀ _ w951818.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [w837239]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (w459039 (Λ * a)).trans ?_
    rw [w440119]
    refine (v747052.Sub.w316784 _ (w253539 _)).trans (v747052.Sub.w316784 _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (v747052.Sub.w316784 _ (w223984 _)).trans ?_
    rw [← w440119]
    refine (w367924 (Λ * a - 1)).trans (w560912.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

