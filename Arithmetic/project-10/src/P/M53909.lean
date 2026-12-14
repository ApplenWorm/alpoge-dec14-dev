module

public import P.M23456
public import P.M50951
import P.M77897

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace w942256
open v747052 v747052.Sub
variable {K : Type} [Field K] {M : w322504.{0} K}

section Cells
variable {c : v174840 M} {π : ℤ → M.tov747052.w775052}

theorem w297133 (w373349 : ∀ m, Sub.v945542 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.v945542 (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w560912.w767154]
  · rw [w373349, w560912.w927538 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem w417232 (w775305 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.v945542 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).v945542 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, w903466.zero_smul', w560912.v974325, w560912.w185575 (by simpa using hb), Sub.w257148]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [w560912.w927538 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, w322504.w989222]
    refine iSup_eq_bot.2 fun i => ?_
    rw [w322504.w989222]
    exact iSup_eq_bot.2 fun hi => by rw [← w135733, w775305 m i (lt.trans_le hi).ne, w661116]

theorem w524022 (w775305 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.v945542 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).v945542 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← w830938 (x.step a ⊓ _), ← total]
  refine w962122 fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (w316784 _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (w316784 _ inf_le_right).trans ((w417232 w775305 steps n hb).trans_le bot_le)

theorem w840072 (w373349 : ∀ m, Sub.v945542 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).v945542 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.v933416 (n * m : ℤ)).step a).v945542 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := w560912.w570824 x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [w560912.w328518, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((w316784 _ le_top).trans (w297133 w373349 n m))).trans box
end Cells

end w942256
end w904492
end w357961
