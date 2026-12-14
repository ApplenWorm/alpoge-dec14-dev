module

public import P.M82324

@[expose] public section

namespace w387988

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

theorem w432809 : w896398 := by
  intro hP hR hG
  obtain ⟨w779472, hCs⟩ := hR
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  refine ⟨⌈exp (2 * log (max C 1) + 14 * w779472)⌉₊ + 1,
    fun W p hΔ hcop hN hp w692786 ↦ ?_⟩
  by_contra w619423
  have w150971 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have w937357 := hCs ℚ (W.baseChange ℚ) p w150971 hp (by omega) w619423
  obtain ⟨w062432, w774704⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← w684110] at w062432 w774704
  rw [← w145603 hcop] at w062432
  have w712974 := hC W hΔ (w903747 W hcop)
  set N := w445573 W
  set j := w420111 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have w122007 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast w692786
    linarith
  have w931902 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤ max C 1 * (N : ℝ) ^ (6 + 1 / 2 : ℝ) := by
    refine le_trans ?_ (w712974.trans (by gcongr; exact le_max_left _ _))
    rw [abs_pow]
    exact_mod_cast max_le_max_right _ (le_max_left _ _)
  have w260099 := log_le_log w931902 hM
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at w260099
  have hB : log N ≤ 2 * log (max C 1) + 14 * w779472 := by
    linarith [mul_le_mul_of_nonneg_right w122007 hj0]
  have hlt : exp (2 * log (max C 1) + 14 * w779472) < N := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN
  exact (lt_log_iff_exp_lt (by positivity)).mpr hlt |>.not_ge hB

end w387988
