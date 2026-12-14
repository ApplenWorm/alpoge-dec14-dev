import P.M95934
import P.M17749

noncomputable section

namespace w403962.w487073.v801307

open NumberField Module _root_.w351061

theorem w074125 {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * ht x := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  replace hx : (a : K) / b = x := hx
  subst hx
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨B, hB⟩ : Ideal.span {a, b} ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (by simp)))
  have hnorm : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B = (Algebra.norm ℤ b).natAbs := by
    rw [← map_mul, ← hB, Ideal.absNorm_span_singleton]
  have w713276 : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B ≠ 0 := by
    rw [hnorm, Int.natAbs_ne_zero]; exact Algebra.norm_ne_zero_iff.mpr w055743
  obtain ⟨hI0, hB0⟩ := mul_ne_zero_iff.mp w713276
  have w463900 : w403962.w525494.w370835 b =
      Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [w403962.w525494.w370835, ← Int.cast_abs, ← Nat.cast_natAbs, ← hnorm, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
  have w774704 := w403962.w525494.w411532 K a b w055743
  have w220495 : ∀ w : InfinitePlace K, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
    fun w => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => w220495 w
  have w894817 := Real.log_natCast_nonneg (Ideal.absNorm B)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, ?_, fun w => ?_⟩
  ·
    have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have w791419 : (b : K) ≠ 0 := by exact_mod_cast w055743
    have e : (y : K) * b = Ideal.absNorm B * a := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hy
    rw [mul_div_assoc', eq_div_iff w791419, e]
  · linarith
  · calc Real.log (max 1 (w ((a : K) / b)))
        ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
          le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
          Finset.single_le_sum (fun v _ => w220495 v) (Finset.mem_univ w)
      _ ≤ _ := by linarith

end w403962.w487073.v801307
