module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset NumberField IsDedekindDomain Height Module

variable {K : Type} [Field K] [NumberField K]

private lemma w800739 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk q x = (Ideal.absNorm q.asIdeal : ℝ) ^ (-v121985 q x) := by
  have h0 : q.valuation K x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    WithZero.toAdd_unzero_eq_log]
  simp [v121985]

private lemma w909292 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk q x) = max 0 (-v121985 q x) * w370835 q := by
  have hN : (0 : ℝ) ≤ w370835 q := Real.log_natCast_nonneg _
  rw [w800739 q hx]
  change max 0 (Real.log _) = _
  rw [Real.log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN, zero_mul]
  rfl

private lemma w620740 (q : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v121985 q (x / y) = v121985 q x - v121985 q y := by
  have hx0 : q.valuation K x ≠ 0 := by simpa using hx
  have hy0 : q.valuation K y ≠ 0 := by simpa using hy
  simp only [v121985, map_div₀, WithZero.log_div hx0 hy0]
  ring

theorem w709830 : w208737 := by
  intro K _ _ S c c' hc hc' w472461 w075085
  set x := c' / c with w366543
  have hx : x ≠ 0 := div_ne_zero hc' hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) ≤ finrank ℚ K * Real.log 2 := by
    have hw : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ Real.log 2 := fun w => by
      have hpos : 0 < w c := w.pos_iff.mpr hc
      have hlt : w x < 2 := by
        rw [w366543, map_div₀, div_lt_iff₀ hpos]
        exact w075085 w
      calc Real.posLog (w x) ≤ Real.posLog 2 :=
            Real.posLog_le_posLog (by linarith [apply_nonneg w x]) hlt.le
        _ = Real.log 2 := Real.posLog_eq_log (by norm_num)
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = finrank ℚ K * Real.log 2 := by
          rw [← sum_mul]; exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log 2) InfinitePlace.sum_mult_eq
  have hoff : ∀ q ∉ S, Real.posLog (FinitePlace.mk q x) = 0 := fun q hq => by
    rw [w909292 q hx, w620740 q hc' hc, w472461 q hq]
    simp
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤
      ∑ q ∈ S, |(v121985 q c' : ℝ) - v121985 q c| * w370835 q := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    calc ∑ᶠ q : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk q x)
        = ∑ q ∈ S, Real.posLog (FinitePlace.mk q x) :=
          finsum_eq_sum_of_support_subset _ fun q hq => by
            by_contra hS
            exact hq (hoff q hS)
      _ ≤ ∑ q ∈ S, |(v121985 q c' : ℝ) - v121985 q c| * w370835 q := by
          refine sum_le_sum fun q _ => ?_
          rw [w909292 q hx, w620740 q hc' hc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
          push_cast
          exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
  have w446516 : logHeight₁ x ≤ finrank ℚ K * Real.log 2 + ∑ q ∈ S, |(v121985 q c' : ℝ) - v121985 q c| * w370835 q := by
    rw [NumberField.logHeight₁_eq]
    exact add_le_add hinf hfin
  rw [v818239, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end w387988.w898504
