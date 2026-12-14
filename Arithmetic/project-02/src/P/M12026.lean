import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Filter Topology
open scoped NNReal

namespace w551249

variable {k : Type} [Field k]

theorem w720961 (v : AbsoluteValue k ℝ) (w573381 : ∀ n : ℕ, v n ≤ 1) (a b : k) (n : ℕ) :
    v (a + b) ^ n ≤ (n + 1) * max (v a) (v b) ^ n := by
  have hM : 0 ≤ max (v a) (v b) := le_max_of_le_left (v.nonneg a)
  rw [← map_pow, add_pow]
  calc v (∑ m ∈ Finset.range (n + 1), a ^ m * b ^ (n - m) * (n.choose m : k))
      ≤ ∑ m ∈ Finset.range (n + 1), v (a ^ m * b ^ (n - m) * (n.choose m : k)) :=
        AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _m ∈ Finset.range (n + 1), max (v a) (v b) ^ n := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [map_mul, map_mul, map_pow, map_pow]
        have h1 : v a ^ m ≤ max (v a) (v b) ^ m :=
          pow_le_pow_left₀ (v.nonneg a) (le_max_left _ _) m
        have h2 : v b ^ (n - m) ≤ max (v a) (v b) ^ (n - m) :=
          pow_le_pow_left₀ (v.nonneg b) (le_max_right _ _) _
        have h12 : v a ^ m * v b ^ (n - m) ≤ max (v a) (v b) ^ m * max (v a) (v b) ^ (n - m) :=
          mul_le_mul h1 h2 (pow_nonneg (v.nonneg b) _) (pow_nonneg hM _)
        calc v a ^ m * v b ^ (n - m) * v (n.choose m : k)
            ≤ max (v a) (v b) ^ m * max (v a) (v b) ^ (n - m) * 1 :=
              mul_le_mul h12 (w573381 _) (v.nonneg _) (mul_nonneg (pow_nonneg hM _) (pow_nonneg hM _))
          _ = max (v a) (v b) ^ n := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hmn]
    _ = (n + 1) * max (v a) (v b) ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem w823316 (v : AbsoluteValue k ℝ) (w573381 : ∀ n : ℕ, v n ≤ 1) (a b : k) :
    v (a + b) ≤ max (v a) (v b) := by
  refine le_of_not_gt fun h => ?_
  set M := max (v a) (v b)
  set x := v (a + b)
  have hM : 0 ≤ M := le_max_of_le_left (v.nonneg a)
  have hx : 0 < x := hM.trans_lt h
  have w190203 : 0 ≤ M / x := div_nonneg hM hx.le
  have w094685 : M / x < 1 := (div_lt_one hx).mpr h
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (M / x) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one w190203 w094685
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one w190203 w094685
    simpa [add_mul] using h1.add h2
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have key := w720961 v w573381 a b n
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hx n)] at hn
  linarith

def v097234 (v : AbsoluteValue k ℝ) (w573381 : ∀ n : ℕ, v n ≤ 1) : Valuation k ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := by
    refine le_max_iff.mpr ?_
    rcases le_total (v a) (v b) with hab | hab
    · exact Or.inr ((w823316 v w573381 a b).trans (max_le hab le_rfl))
    · exact Or.inl ((w823316 v w573381 a b).trans (max_le le_rfl hab))

end w551249

theorem w603359 : w458715 := by
  intro k _ v w573381
  exact ⟨w551249.v097234 v w573381, rfl⟩

end w439130.w893729.Val
