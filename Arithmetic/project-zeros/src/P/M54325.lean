module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w211363

theorem w892141 {κ m N n : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 : ℝ} (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hn : 2 * w223642 < (2 : ℝ) ^ n) :
    Function.Injective fun (x : w799124 𝓔 N) (α : w536022 κ m) => ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((w877402 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ w877402 𝓔 N y α - w877402 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (w877402 𝓔 N x α) (w877402 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(w877402 𝓔 N y α : ℝ) - w877402 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(w877402 𝓔 N y α : ℝ) - w877402 𝓔 N x α| ≤ |(w877402 𝓔 N y α : ℝ)| + |(w877402 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ w223642 + w223642 := add_le_add (hR y α) (hR x α)
      _ = 2 * w223642 := by ring
      _ < 2 ^ n := hn
  have hz : |w877402 𝓔 N y α - w877402 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|w877402 𝓔 N y α - w877402 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end w920300.Filter.w211363
