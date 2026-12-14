module
public import P.M90746
import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w569116
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w995299 {a a' : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (ha' : w849085 n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ v383305 p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    w521941 p n a a' ≤ n * (δ ^ 2 * (w099946 p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, w629832 p (w883580.v036057 p (a m)) (w883580.v036057 p (a' m)) ≤ δ ^ 2 * (w099946 p).real Set.univ := by
    intro m _
    have w167635 : ∀ μ, (((w883580.v036057 p (a m) μ : ℝ≥0) : ℝ) - (w883580.v036057 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc w629832 p (w883580.v036057 p (a m)) (w883580.v036057 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂w099946 p := by
          unfold w629832
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall w167635)
      _ = δ ^ 2 * (w099946 p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc w521941 p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (w099946 p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (w099946 p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w401202 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ w401640 p n N a c := by
  unfold w401640
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold v383305; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := w382369 (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ w441589 N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (w441589 N (a - c) m μ : ℝ) ≤ w975879 N (a - c) m μ := by exact_mod_cast h
  nlinarith

end w883580.Cone.w569116
