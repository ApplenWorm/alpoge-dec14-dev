import Mathlib
import P.M33870
import P.M62015

namespace v648205
namespace Core
namespace v642739

open Complex Filter Topology Metric

theorem w692158 {ι : Type*} (p : ι → ℂ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (K : ℝ)
    (h : ∀ R : ℝ, 0 ≤ R → ∀ T : Finset ι, (∀ i ∈ T, ‖p i‖ ≤ R) →
      ∑ i ∈ T, μ i ≤ K * (1 + R) ^ (3 / 2 : ℝ)) :
    Summable (fun i => μ i * (1 + ‖p i‖) ^ (-(7 / 4 : ℝ))) := by
  classical
  obtain ⟨K', hKK', w382530⟩ : ∃ K' : ℝ, K ≤ K' ∧ 0 ≤ K' := ⟨max K 0, le_max_left _ _, le_max_right _ _⟩
  have hr0 : (0:ℝ) ≤ (2:ℝ) ^ (-(1/4:ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2:ℝ) ^ (-(1/4:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hex : ∀ i, ∃ k : ℕ, 1 + ‖p i‖ ≤ (2:ℝ) ^ k := fun i =>
    (pow_unbounded_of_one_lt (1 + ‖p i‖) (by norm_num : (1:ℝ) < 2)).imp fun _ h => h.le
  obtain ⟨m, hm1, w304552⟩ : ∃ m : ι → ℕ, (∀ i, 1 + ‖p i‖ ≤ (2:ℝ) ^ m i) ∧
      (∀ i, (2:ℝ) ^ m i ≤ 2 * (1 + ‖p i‖)) := by
    refine ⟨fun i => Nat.find (hex i), fun i => Nat.find_spec (hex i), fun i => ?_⟩
    show (2:ℝ) ^ Nat.find (hex i) ≤ 2 * (1 + ‖p i‖)
    rcases hmi : Nat.find (hex i) with _ | j
    · rw [pow_zero]
      linarith [norm_nonneg (p i)]
    · have hj : j < Nat.find (hex i) := by omega
      have hn := Nat.find_min (hex i) hj
      push Not at hn
      rw [pow_succ]
      linarith
  have hw : ∀ i, (1 + ‖p i‖) ^ (-(7/4:ℝ)) ≤ 4 * ((2:ℝ) ^ m i) ^ (-(7/4:ℝ)) := by
    intro i
    have hpos : 0 < (2:ℝ) ^ m i / 2 := by positivity
    have h1 : (1 + ‖p i‖) ^ (-(7/4:ℝ)) ≤ ((2:ℝ) ^ m i / 2) ^ (-(7/4:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith [w304552 i]) (by norm_num)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul] at h1
    have h4 : (2:ℝ) ^ (7/4:ℝ) ≤ 4 := by
      calc (2:ℝ) ^ (7/4:ℝ) ≤ (2:ℝ) ^ (2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    have h5 : 0 ≤ ((2:ℝ) ^ m i) ^ (-(7/4:ℝ)) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have w449436 : ∀ (T : Finset ι) (k : ℕ),
      ∑ i ∈ T.filter (fun i => 1 + ‖p i‖ ≤ (2:ℝ) ^ k), μ i ≤ K' * ((2:ℝ) ^ k) ^ (3/2:ℝ) := by
    intro T k
    have hk : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h' := h ((2:ℝ) ^ k - 1) (by linarith) (T.filter (fun i => 1 + ‖p i‖ ≤ (2:ℝ) ^ k)) (by
      intro i hi
      rw [Finset.mem_filter] at hi
      linarith [hi.2])
    have e : (1:ℝ) + ((2:ℝ) ^ k - 1) = 2 ^ k := by ring
    rw [e] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (by positivity) _))
  have w462571 : ∀ k : ℕ, ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) * ((2:ℝ) ^ k) ^ (3/2:ℝ) =
      ((2:ℝ) ^ (-(1/4:ℝ))) ^ k := by
    intro k
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast (2:ℝ) k,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast ((2:ℝ) ^ (-(1/4:ℝ))) k,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  refine summable_of_sum_le (c := 4 * K' * (1 - (2:ℝ) ^ (-(1/4:ℝ)))⁻¹)
    (fun i => mul_nonneg (hμ i) (Real.rpow_nonneg (by positivity) _)) ?_
  intro T
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ T, m i < N :=
    ⟨T.sup m + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup hi)⟩
  have w586911 : ∀ i ∈ T, μ i * (1 + ‖p i‖) ^ (-(7/4:ℝ)) ≤ ∑ k ∈ Finset.range N,
      μ i * (4 * if 1 + ‖p i‖ ≤ (2:ℝ) ^ k then ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) else 0) := by
    intro i hi
    have hmem : m i ∈ Finset.range N := Finset.mem_range.2 (hN i hi)
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => μ i *
      (4 * if 1 + ‖p i‖ ≤ (2:ℝ) ^ k then ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) else 0)) (fun k _ => ?_) hmem)
    · simp only [hm1 i, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hw i) (hμ i)
    · refine mul_nonneg (hμ i) (mul_nonneg (by norm_num) ?_)
      split_ifs
      · exact Real.rpow_nonneg (by positivity) _
      · exact le_rfl
  calc ∑ i ∈ T, μ i * (1 + ‖p i‖) ^ (-(7/4:ℝ))
      ≤ ∑ i ∈ T, ∑ k ∈ Finset.range N,
          μ i * (4 * if 1 + ‖p i‖ ≤ (2:ℝ) ^ k then ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) else 0) :=
        Finset.sum_le_sum w586911
    _ = ∑ k ∈ Finset.range N, 4 * ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) *
          ∑ i ∈ T.filter (fun i => 1 + ‖p i‖ ≤ (2:ℝ) ^ k), μ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ k ∈ Finset.range N, 4 * K' * ((2:ℝ) ^ (-(1/4:ℝ))) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 : 0 ≤ 4 * ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
        calc 4 * ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) * ∑ i ∈ T.filter (fun i => 1 + ‖p i‖ ≤ (2:ℝ) ^ k), μ i
            ≤ 4 * ((2:ℝ) ^ k) ^ (-(7/4:ℝ)) * (K' * ((2:ℝ) ^ k) ^ (3/2:ℝ)) :=
              mul_le_mul_of_nonneg_left (w449436 T k) h0
          _ = 4 * K' * (((2:ℝ) ^ k) ^ (-(7/4:ℝ)) * ((2:ℝ) ^ k) ^ (3/2:ℝ)) := by ring
          _ = 4 * K' * ((2:ℝ) ^ (-(1/4:ℝ))) ^ k := by rw [w462571]
    _ = 4 * K' * ∑ k ∈ Finset.range N, ((2:ℝ) ^ (-(1/4:ℝ))) ^ k := by rw [Finset.mul_sum]
    _ ≤ 4 * K' * (1 - (2:ℝ) ^ (-(1/4:ℝ)))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) w382530)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
          (summable_geometric_of_lt_one hr0 hr1)

end v642739
end Core
end v648205
