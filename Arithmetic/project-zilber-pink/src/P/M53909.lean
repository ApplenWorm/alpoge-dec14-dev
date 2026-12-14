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
  rw [w373349]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w560912.w767154]
  · rw [w560912.w927538 (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem w417232 (w775305 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.v945542 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).v945542 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [w560912.w767154, not_le.2 hb, v747052.Sub.w257148]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [w560912.w927538 (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.w702029 _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.w702029 _).le_iff_le.1 ?_
  rw [← Sub.w135733, w775305 m i (by omega), Sub.w661116]

theorem w524022 (w775305 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.v945542 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).v945542 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.w830938 _).symm.le.trans (total ▸ w962122 fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.w702029 _).monotone_l inf_le_right).trans
      ((w417232 w775305 steps n hm).le.trans bot_le)
  · exact ((Sub.w702029 _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem w840072 (w373349 : ∀ m, Sub.v945542 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).v945542 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.v933416 (n * m : ℤ)).step a).v945542 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [w560912.w328518]
  refine (le_inf (keep _ m) (((Sub.w702029 _).monotone_l le_top).trans (w297133 w373349 n m))).trans ?_
  convert w560912.w570824 x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end w942256
end w904492
end w357961
