module
public import P.M87818

@[expose] public section

open Real

private theorem w633320 {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 1) / ((x + 1) * x) ≤ (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hdiff : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [Real.log_div (by positivity) hx0.ne'] at h
    have : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have w463900 : 0 ≤ Real.log (x + 1) - Real.log x := by
    have := Real.log_le_log hx0 (show x ≤ x + 1 by linarith)
    linarith
  have hmul : (x + 1) * (Real.log (x + 1) - Real.log x) ≤ 2 := by
    calc (x + 1) * (Real.log (x + 1) - Real.log x) ≤ (x + 1) * (1 / x) :=
          mul_le_mul_of_nonneg_left hdiff (by linarith)
      _ = 1 + 1 / x := by field_simp
      _ ≤ 2 := by
          have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
          linarith
  have key : Real.log (x + 1) ≤ (x + 1) * (Real.log x + 2) - x * (Real.log (x + 1) + 2) := by
    nlinarith
  calc Real.log (x + 1) / ((x + 1) * x)
      ≤ ((x + 1) * (Real.log x + 2) - x * (Real.log (x + 1) + 2)) / ((x + 1) * x) :=
        div_le_div_of_nonneg_right key (by positivity)
    _ = (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) := by
        field_simp

private theorem w528466 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 2 (n + 1), Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      2 - (Real.log n + 2) / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have step := w633320 hx
    push_cast
    have : ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) = ((n : ℝ) + 1) * n := by ring
    rw [this]
    linarith

private theorem w269381 (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
  have hsub : Nat.primesBelow (n + 1) ⊆ Finset.Ico 2 (n + 1) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [Finset.mem_Ico]
    exact ⟨hp.2.two_le, hp.1⟩
  have w201631 : ∀ k ∈ Finset.Ico 2 (n + 1), k ∉ Nat.primesBelow (n + 1) →
      0 ≤ Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    have w053627 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    exact div_nonneg (Real.log_natCast_nonneg k) this
  have hG : 0 ≤ (Real.log n + 2) / n := by
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  calc ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Ico 2 (n + 1), Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub w201631
    _ ≤ 2 - (Real.log n + 2) / n := w528466 n hn
    _ ≤ 2 := by linarith

private theorem w197707 (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / ((p : ℝ) - 1) ≤
      Real.log n + Real.log 4 + 2 := by
  have hsplit : ∀ p ∈ Nat.primesBelow (n + 1), Real.log p / ((p : ℝ) - 1) =
      Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  linarith [w754116 n hn, w269381 n hn]

theorem w788813 {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (w209012 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∑ l ∈ S, Real.log l / ((l : ℝ) - 1) ≤ Real.log S₀ + 6 := by
  set n := ⌊S₀⌋₊ with w910356
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast w209012)
  have hnS : (n : ℝ) ≤ S₀ := Nat.floor_le (by linarith)
  have hSn : S₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one S₀
  have w555781 : Real.log n ≤ Real.log S₀ :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnS
  have w455866 : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => l ≤ n)]
  have w740289 : ∑ l ∈ S.filter (fun l => l ≤ n), Real.log l / ((l : ℝ) - 1) ≤
      Real.log n + Real.log 4 + 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (w197707 n hn)
    · intro l hl
      rw [Finset.mem_filter] at hl
      rw [Nat.mem_primesBelow]
      exact ⟨by omega, hS l hl.1⟩
    · intro p hp _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have w657095 : ∑ l ∈ S.filter (fun l => ¬ l ≤ n), Real.log l / ((l : ℝ) - 1) ≤ 2 := by
    have hS0 : 0 < S₀ := by linarith
    have w167635 : ∀ l ∈ S.filter (fun l => ¬ l ≤ n),
        Real.log l / ((l : ℝ) - 1) ≤ 2 / S₀ * Real.log l := by
      intro l hl
      rw [Finset.mem_filter] at hl
      have w667311 : (2 : ℝ) ≤ l := by exact_mod_cast (hS l hl.1).two_le
      have w604852 : S₀ < l := by
        have : n + 1 ≤ l := by omega
        have : (n : ℝ) + 1 ≤ l := by exact_mod_cast this
        linarith
      calc Real.log l / ((l : ℝ) - 1) ≤ Real.log l / (S₀ / 2) :=
            div_le_div_of_nonneg_left (Real.log_natCast_nonneg l) (by positivity) (by linarith)
        _ = 2 / S₀ * Real.log l := by field_simp
    have hsub : ∑ l ∈ S.filter (fun l => ¬ l ≤ n), Real.log l ≤ ∑ l ∈ S, Real.log l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l _ _ => Real.log_natCast_nonneg l)
    calc ∑ l ∈ S.filter (fun l => ¬ l ≤ n), Real.log l / ((l : ℝ) - 1)
        ≤ ∑ l ∈ S.filter (fun l => ¬ l ≤ n), 2 / S₀ * Real.log l := Finset.sum_le_sum w167635
      _ = 2 / S₀ * ∑ l ∈ S.filter (fun l => ¬ l ≤ n), Real.log l := by rw [Finset.mul_sum]
      _ ≤ 2 / S₀ * S₀ := mul_le_mul_of_nonneg_left (hsub.trans hsum) (by positivity)
      _ = 2 := by field_simp
  linarith
