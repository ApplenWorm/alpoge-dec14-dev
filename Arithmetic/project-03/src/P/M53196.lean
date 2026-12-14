module
public import P.M26121

@[expose] public section

namespace w439130.v447140.v804606

private lemma w792990 {n : ℕ} (z : Fin n → ℂ) {R : ℝ} (hR : 0 < R) :
    w069693 (fun s => if ‖z s‖ = R then z s / (R : ℂ) else 1) := by
  intro s
  by_cases h : ‖z s‖ = R
  · simp only [h, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact div_self hR.ne'
  · simp [h]

private lemma w654552 {n : ℕ} (e z : Fin n → ℂ) {R : ℝ} (hR : R ≠ 0) (m₁ p : ℕ) :
    w429092 e z R (m₁ + p) = (R : ℂ) ^ p * (w429092 e z R m₁ +
      ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R),
        e s * z s ^ m₁ * ((z s / (R : ℂ)) ^ p - 1)) := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  unfold w429092
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have w462571 : (R : ℂ) ^ p * (z s / (R : ℂ)) ^ p = z s ^ p := by
    rw [← mul_pow, mul_div_cancel₀ _ hR']
  calc e s * z s ^ (m₁ + p) = e s * z s ^ m₁ * ((R : ℂ) ^ p * (z s / (R : ℂ)) ^ p) := by
        rw [w462571, pow_add]; ring
    _ = (R : ℂ) ^ p * (e s * z s ^ m₁ + e s * z s ^ m₁ * ((z s / (R : ℂ)) ^ p - 1)) := by ring

theorem w447848 : w493600 := by
  intro hTR n e z R hR _ m₁ hneg M
  set F := Finset.univ.filter (fun s => ‖z s‖ = R)
  set V := w429092 e z R m₁ with hV
  set C : ℝ := ∑ s ∈ F, ‖e s * z s ^ m₁‖ with hC
  have w819175 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set η : ℝ := -V.re / (C + 1)
  have w458178 : 0 < η := div_pos (by linarith) (by linarith)
  have w564544 : η * (C + 1) = -V.re := div_mul_cancel₀ _ (by linarith)
  obtain ⟨p, hMp, -, hp⟩ := hTR n _ (w792990 z hR) η w458178 M
  refine ⟨m₁ + p, le_add_left hMp, ?_⟩
  set W := ∑ s ∈ F, e s * z s ^ m₁ * ((z s / (R : ℂ)) ^ p - 1) with hW
  have w571209 : ‖W‖ ≤ C * η := by
    calc ‖W‖ ≤ ∑ s ∈ F, ‖e s * z s ^ m₁ * ((z s / (R : ℂ)) ^ p - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ F, ‖e s * z s ^ m₁‖ * η := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs' : ‖z s‖ = R := (Finset.mem_filter.1 hs).2
          have hps := hp s
          simp only [hs', ite_true] at hps
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hps.le (norm_nonneg _)
      _ = C * η := by rw [hC, Finset.sum_mul]
  have hsum : (V + W).re < 0 := by
    have w795422 : W.re ≤ ‖W‖ := Complex.re_le_norm W
    rw [Complex.add_re]
    nlinarith
  rw [w654552 e z hR.ne' m₁ p, ← hV, ← hW]
  have hcast : (R : ℂ) ^ p = ((R ^ p : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (pow_pos hR p) hsum

end w439130.v447140.v804606
