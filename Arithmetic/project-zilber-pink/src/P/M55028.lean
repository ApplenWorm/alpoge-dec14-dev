import Mathlib

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem w620826 {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    HasSum (LSeries.term (fun n ↦ ∑ k ∈ Finset.Icc 1 n, if q ^ k = n then (1 / k : ℂ) else 0) s)
      (-Complex.log (1 - (q : ℂ) ^ (-s))) := by
  set z : ℂ := (q : ℂ) ^ (-s) with hz
  have w190203 : 0 < q := by omega
  have w094685 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have w815141 : ‖z‖ < 1 := by
    rw [hz, Complex.norm_natCast_cpow_of_pos w190203]
    exact Real.rpow_lt_one_of_one_lt_of_neg w094685 (by simp only [Complex.neg_re]; linarith)
  have hT := Complex.hasSum_taylorSeries_neg_log w815141
  have hinj : Function.Injective (fun k : ℕ ↦ q ^ k) := Nat.pow_right_injective hq
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [LSeries.term_def]
    split_ifs with h0
    · rfl
    · rw [Finset.sum_eq_zero, zero_div]
      intro k _
      rw [ite_eq_right_iff]
      exact fun h ↦ absurd ⟨k, h⟩ hn
  · convert hT using 1
    funext k
    simp only [Function.comp_apply]
    have w912812 : q ^ k ≠ 0 := pow_ne_zero _ (by omega)
    rw [LSeries.term_of_ne_zero w912812]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have w651868 : q ≠ 1 := by omega
      simp [w651868]
    · have w639332 : (∑ j ∈ Finset.Icc 1 (q ^ k), if q ^ j = q ^ k then (1 / j : ℂ) else 0)
          = 1 / k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd (hinj h) hj
        · intro hk'
          exfalso
          apply hk'
          rw [Finset.mem_Icc]
          exact ⟨hk, (Nat.lt_pow_self (by omega)).le⟩
      rw [w639332]
      have w462571 : ((q ^ k : ℕ) : ℂ) ^ s = ((q : ℂ) ^ s) ^ k := by
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      rw [w462571, hz, Complex.cpow_neg, inv_pow]
      field_simp

end w052580

end v648205
