module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 Real WeierstrassCurve

private lemma w747642 {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma w903747 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : w588313 W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := w747642 (h.pow_right (n := 3)) hΔ.symm hc.symm
  have w532320 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have w401122 : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [w401122, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs w532320)

private lemma w145603 {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    w445573 W = w856042 W.Δ.natAbs := by
  unfold w445573 w537826 w856042
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have w057951 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' w057951 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma w684110 (W : WeierstrassCurve ℤ) :
    w420111 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [w420111, baseChange, map_c₄, map_Δ]

private lemma w907918 : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma w327350 {k : ℕ} (hk : 1 ≤ k) :
    log (w813073 k : ℝ) = 1800 * log 2 + 13 * log k := by
  have w532320 : (k : ℝ) ≠ 0 := by positivity
  rw [w813073, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem w396537 : w846288 := by
  intro hP hR k hk hG W p hΔ hcop hN hp w692786
  by_contra w619423
  have w150971 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have w937357 := hR ℚ (W.baseChange ℚ) p w150971 hp (by omega) w619423
  obtain ⟨w062432, w774704⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← w684110] at w062432 w774704
  rw [← w145603 hcop] at w062432
  have w712974 := hG W hΔ (w903747 W hcop)
  set N := w445573 W
  set j := w420111 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have w122007 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast w692786
    linarith
  have w931902 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ w712974
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have w260099 := log_le_log w931902 hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at w260099
  have w859713 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have w354342 : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [w354342, w859713] at w260099
  have w911673 := w907918
  have w264636 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have w532320 : 0 ≤ log (k : ℝ) := log_nonneg w578897
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [w452801, Nat.cast_ofNat] at w937357
    linarith [mul_le_mul_of_nonneg_right w122007 hj0]
  have hlt : (w813073 k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold w813073; positivity)) hlt
  rw [w327350 hk] at this
  exact this.not_ge hB

end w387988.w593100
