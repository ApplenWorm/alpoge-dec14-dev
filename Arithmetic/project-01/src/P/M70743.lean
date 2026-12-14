import Mathlib.Analysis.SpecificLimits.Basic

namespace w595962.v240081.w011453

open Filter Topology

variable {f : ℕ → ℝ} {C D : ℝ}

theorem w801328 (up : ∀ j, f (2 * j) ≤ 4 * f j + C) (low : ∀ j, 4 * f j ≤ f (2 * j) + D) (j : ℕ) :
    ∃ h, Tendsto (fun k : ℕ => f (2 ^ k * j) / 4 ^ k) atTop (𝓝 h) ∧ |f j - h| ≤ max C D / 3 := by
  have step (k : ℕ) : dist (f (2 ^ k * j) / 4 ^ k) (f (2 ^ (k + 1) * j) / 4 ^ (k + 1)) ≤
      max C D / 4 * (1 / 4) ^ k := by
    have p : (0 : ℝ) < 4 ^ k := by positivity
    have e : 2 ^ (k + 1) * j = 2 * (2 ^ k * j) := by ring
    rw [e, Real.dist_eq, show f (2 ^ k * j) / 4 ^ k - f (2 * (2 ^ k * j)) / 4 ^ (k + 1) =
      (4 * f (2 ^ k * j) - f (2 * (2 ^ k * j))) / 4 ^ (k + 1) by rw [pow_succ]; field_simp,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (k + 1)), div_le_iff₀ (by positivity),
      show max C D / 4 * (1 / 4) ^ k * 4 ^ (k + 1) = max C D by rw [pow_succ, one_div_pow]; field_simp]
    have := up (2 ^ k * j)
    have := low (2 ^ k * j)
    rw [abs_le]
    constructor <;> linarith [le_max_left C D, le_max_right C D]
  obtain ⟨h, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) step)
  have d := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) step t
  refine ⟨h, t, ?_⟩
  rw [Real.dist_eq] at d
  simp only [pow_zero, one_mul, div_one] at d
  rw [show (max C D / 4 / (1 - 1 / 4) : ℝ) = max C D / 3 by ring] at d
  exact d

theorem w426526 (par : ∀ m n, n ≤ m → f (m + n) + f (m - n) ≤ 2 * f m + 2 * f n + C)
    (low : ∀ j, 4 * f j ≤ f (2 * j) + D) : ∃ η, Tendsto (fun j : ℕ => f j / j ^ 2) atTop (𝓝 η) := by
  have up (j : ℕ) : f (2 * j) ≤ 4 * f j + (C - f 0) := by
    have := par j j le_rfl
    rw [Nat.sub_self, ← two_mul] at this
    linarith
  choose h t b using w801328 up low
  have small : Tendsto (fun k : ℕ => C * (1 / 4) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul C
  have double (j : ℕ) : h (2 * j) = 4 * h j := by
    refine tendsto_nhds_unique (t (2 * j)) ((((t j).comp (tendsto_add_atTop_nat 1)).const_mul 4).congr fun k => ?_)
    simp only [Function.comp_apply]
    rw [show 2 ^ (k + 1) * j = 2 ^ k * (2 * j) by ring, pow_succ]
    field_simp
  have upper (m n : ℕ) (hnm : n ≤ m) : h (m + n) + h (m - n) ≤ 2 * h m + 2 * h n := by
    have lim := (((t m).const_mul 2).add ((t n).const_mul 2)).add small
    rw [add_zero] at lim
    refine le_of_tendsto_of_tendsto' ((t (m + n)).add (t (m - n))) lim fun k => ?_
    have p : (0 : ℝ) < 4 ^ k := by positivity
    have k := par (2 ^ k * m) (2 ^ k * n) (Nat.mul_le_mul_left _ hnm)
    rw [← mul_add, ← Nat.mul_sub] at k
    rw [one_div_pow, mul_one_div]
    have := div_le_div_of_nonneg_right k p.le
    simp only [add_div, mul_div_assoc] at this
    exact this
  have exact (m n : ℕ) (hnm : n ≤ m) : h (m + n) + h (m - n) = 2 * h m + 2 * h n := by
    have k := upper (m + n) (m - n) (by omega)
    rw [show m + n + (m - n) = 2 * m by omega, show m + n - (m - n) = 2 * n by omega, double, double] at k
    linarith [upper m n hnm]
  have zero : h 0 = 0 := by linarith [double 0]
  have square (j : ℕ) : h j = j ^ 2 * h 1 ∧ h (j + 1) = (j + 1 : ℕ) ^ 2 * h 1 := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have k := exact (j + 1) 1 (by omega)
      rw [show j + 1 + 1 = j + 2 by omega, show j + 1 - 1 = j by omega, ih.1, ih.2] at k
      push_cast at k ⊢
      linarith
  refine ⟨h 1, ?_⟩
  have w305471 : Tendsto (fun j : ℕ => (max (C - f 0) D / 3) / (j : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have lo := (tendsto_const_nhds (x := h 1)).sub w305471
  have hi := (tendsto_const_nhds (x := h 1)).add w305471
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have bound (j : ℕ) (hj : 1 ≤ j) : (0 : ℝ) < (j : ℝ) ^ 2 ∧ |f j - (j : ℝ) ^ 2 * h 1| ≤ max (C - f 0) D / 3 :=
    ⟨by positivity, (square j).1 ▸ b j⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨q, a⟩ := bound j hj
    rw [le_div_iff₀ q, sub_mul, div_mul_cancel₀ _ q.ne']
    linarith [(abs_le.1 a).1]
  · filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨q, a⟩ := bound j hj
    rw [div_le_iff₀ q, add_mul, div_mul_cancel₀ _ q.ne']
    linarith [(abs_le.1 a).2]

end w595962.v240081.w011453
