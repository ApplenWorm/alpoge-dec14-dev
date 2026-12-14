import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w859958
open w772194 (v506607 w142498)

private theorem w646878 {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {m : ℕ} {C : ℝ}
    (h : ∀ t, ‖φ t‖ ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ m) {k : ℕ} (hk : m < k) : iteratedDeriv k φ 0 = 0 := by
  have hlim : Tendsto (fun R : ℝ => k.factorial * ((|C| + 1) * 2 ^ m) * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((k.factorial : ℝ) * ((|C| + 1) * 2 ^ m))
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have w221876 : 0 < R := one_pos.trans_le hR
  have hb : ∀ z ∈ sphere (0 : ℂ) R, ‖φ z‖ ≤ (|C| + 1) * 2 ^ m * R ^ m := fun z hz => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((h z).trans ?_)
    rw [mem_sphere_zero_iff_norm.1 hz]
    calc C * (1 + R ^ 2) ^ m ≤ (|C| + 1) ^ 2 * ((2 * R) ^ 2) ^ m := by
          gcongr
          · nlinarith [le_abs_self C, abs_nonneg C]
          · nlinarith
      _ = ((|C| + 1) * 2 ^ m * R ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]; ring
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k w221876 hφ.diffContOnCl hb).trans ?_
  calc k.factorial * ((|C| + 1) * 2 ^ m * R ^ m) / R ^ k
      ≤ k.factorial * ((|C| + 1) * 2 ^ m * R ^ m) / R ^ (m + 1) := by gcongr; exact hk
    _ = k.factorial * ((|C| + 1) * 2 ^ m) * R⁻¹ := by rw [pow_succ]; field_simp

theorem w887996 {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {m : ℕ} {C : ℝ}
    (h : ∀ t, ‖φ t‖ ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ m) :
    φ 1 = ∑ k ∈ Finset.range (m + 1), (k.factorial : ℂ)⁻¹ * iteratedDeriv k φ 0 := by
  have hs := Complex.hasSum_taylorSeries_of_entire hφ 0 1
  simp only [sub_zero, one_pow, smul_eq_mul, one_mul] at hs
  refine hs.unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [w646878 hφ h (by simpa using hk), mul_zero]

theorem w275907 {n k : ℕ} (L : ContinuousMultilinearMap ℂ (fun _ : Fin k => v506607 n) ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q.totalDegree ≤ k ∧ ∀ ξ, L (fun _ => ξ) = MvPolynomial.eval ξ Q := by
  refine ⟨∑ r : Fin k → Fin n, L (fun j => Pi.single (r j) 1) • ∏ j, MvPolynomial.X (r j), ?_, fun ξ => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    simpa using MvPolynomial.totalDegree_finsetProd Finset.univ fun j => (MvPolynomial.X (r j) : MvPolynomial _ ℂ)
  · have hξ : ξ = ∑ i, ξ i • (Pi.single i 1 : v506607 n) := pi_eq_sum_univ' ξ
    calc L (fun _ => ξ) = L fun _ => ∑ i, ξ i • (Pi.single i 1 : v506607 n) := by rw [← hξ]
      _ = _ := by simp [L.map_sum, L.map_smul_univ, mul_comm]

theorem w753212 {n m : ℕ} {g : v506607 n → ℂ} (hg : AnalyticOnNhd ℂ g univ) {C : ℝ}
    (h : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C * (1 + w142498 ξ) ^ m) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q.totalDegree ≤ m ∧ ∀ ξ, g ξ = MvPolynomial.eval ξ Q := by
  choose Q hQ hQe using fun k => w275907 (iteratedFDeriv ℂ k g 0)
  have hc : ContDiff ℂ ⊤ g := contDiffOn_univ.1 (hg.contDiffOn uniqueDiffOn_univ)
  refine ⟨∑ k ∈ Finset.range (m + 1), (k.factorial : ℂ)⁻¹ • Q k, ?_, fun ξ => ?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun k hk =>
      (MvPolynomial.totalDegree_smul_le _ _).trans ((hQ k).trans (by simpa [Nat.lt_succ_iff] using hk))
  · let l : ℂ →L[ℂ] v506607 n := ContinuousLinearMap.toSpanSingleton ℂ ξ
    have hb : ∀ t, ‖(g ∘ l) t‖ ^ 2 ≤ |C| * (1 + w142498 ξ) ^ m * (1 + ‖t‖ ^ 2) ^ m := fun t => by
      have h0 := w584610 ξ
      refine (h (t • ξ)).trans ?_
      rw [w124187, mul_assoc, ← mul_pow]
      gcongr
      · exact le_abs_self C
      · nlinarith [sq_nonneg ‖t‖]
    have h1 := w887996 ((hc.differentiable (by simp)).comp l.differentiable) hb
    simp only [iteratedDeriv_eq_iteratedFDeriv, l.iteratedFDeriv_comp_right hc _ le_top] at h1
    simpa [l, ← hQe] using h1

end w439130.w705092.v776857.w859958
