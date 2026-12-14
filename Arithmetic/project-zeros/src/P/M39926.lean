module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace w920300.v349236.w961191

theorem w777085 (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) = (n.choose 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
    push_cast
    ring

theorem w215911 {x μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ max 0 x - max 0 (x - μ) ∧ max 0 x - max 0 (x - μ) ≤ μ := by
  rcases le_total 0 (x - μ) with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left hx, sub_zero]
    exact ⟨le_max_left _ _, max_le hμ (by linarith)⟩

theorem w105248 {x μ : ℝ} (hμ : 0 ≤ μ) : max 0 x - max 0 (x - μ) = μ ∨ max 0 (x - μ) = 0 := by
  rcases le_total 0 (x - μ) with hx | hx
  · left
    rw [max_eq_right hx, max_eq_right (by linarith)]
    ring
  · right
    exact max_eq_left hx

open scoped Classical in
theorem w365619 {I μ t : ℝ} (ht : 0 < t) (htμ : t ≤ μ) (j : ℕ) (d : ℝ)
    (hd : d = if Int.fract (I / μ) * μ < t then Int.fract (I / μ) * μ else 0) :
    max 0 (I - (j : ℝ) * μ - d) - max 0 (I - (j : ℝ) * μ - d - μ) = 0 ∨
      (t ≤ max 0 (I - (j : ℝ) * μ - d) - max 0 (I - (j : ℝ) * μ - d - μ) ∧
        max 0 (I - (j : ℝ) * μ - d) - max 0 (I - (j : ℝ) * μ - d - μ) ≤ μ) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le ht htμ
  obtain ⟨q, hq⟩ : ∃ q, q = I / μ := ⟨_, rfl⟩
  have hIq : I = ((⌊q⌋ : ℝ) + Int.fract q) * μ := by
    rw [Int.floor_add_fract, hq, div_mul_cancel₀ _ hμ0.ne']
  have hr0 := Int.fract_nonneg q
  have hr1 := Int.fract_lt_one q
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊q⌋ - (j : ℤ) := ⟨_, rfl⟩
  have hnR : (n : ℝ) = (⌊q⌋ : ℝ) - (j : ℝ) := by rw [hn]; push_cast; ring
  have key : 0 < I - (j : ℝ) * μ - d → I - (j : ℝ) * μ - d < μ → t ≤ I - (j : ℝ) * μ - d := by
    rw [hd, ← hq]
    split_ifs with hc
    · intro h0 h1
      exfalso
      have e : I - (j : ℝ) * μ - Int.fract q * μ = (n : ℝ) * μ := by rw [hIq, hnR]; ring
      rw [e] at h0 h1
      have w143865 : (0 : ℝ) < n := by
        by_contra hc'
        push_neg at hc'
        nlinarith
      have w160907 : (0 : ℤ) < n := by exact_mod_cast w143865
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      nlinarith
    · intro h0 h1
      push_neg at hc
      have e : I - (j : ℝ) * μ - 0 = ((n : ℝ) + Int.fract q) * μ := by rw [hIq, hnR]; ring
      rw [e] at h0 h1 ⊢
      have ha : 0 < (n : ℝ) + Int.fract q := by
        by_contra hc'
        push_neg at hc'
        nlinarith
      have hb : (n : ℝ) + Int.fract q < 1 := by
        by_contra hc'
        push_neg at hc'
        nlinarith
      have w888618 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      have w168975 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      have hz : n = 0 := by omega
      rw [hz, Int.cast_zero, zero_add]
      exact hc
  generalize I - (j : ℝ) * μ - d = y at key ⊢
  rcases le_or_gt y 0 with hy | hy
  · left
    rw [max_eq_left hy, max_eq_left (by linarith)]
    ring
  · right
    rcases le_or_gt μ y with hy' | hy'
    · rw [max_eq_right hy.le, max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [max_eq_right hy.le, max_eq_left (by linarith), sub_zero]
      exact ⟨key hy hy', hy'.le⟩

end w920300.v349236.w961191

