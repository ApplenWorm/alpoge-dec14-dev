import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w086072
open MeasureTheory IntermediateField
open scoped ENNReal

theorem w131251 {a b w q N : ℝ} {m : ℕ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 < b)
    (hq : 0 < q) (h1 : a * (w / b) ^ m ≤ N) (h2 : a * (q / b) ^ m ≤ N) :
    a ^ (2 / m : ℝ) ≤ N ^ (2 / m : ℝ) * b ^ 2 * (max w q)⁻¹ ^ 2 := by
  have hR : 0 < max w q := lt_of_lt_of_le hq (le_max_right _ _)
  have h3 : a * (max w q / b) ^ m ≤ N := by
    rcases le_total w q with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have hN : 0 ≤ N := le_trans (by positivity) h3
  have e : a = a * (max w q / b) ^ m * (b / max w q) ^ m := by
    rw [mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm (max w q) b,
      div_self (by positivity), one_pow, mul_one]
  have h4 : a ≤ N * (b / max w q) ^ m := by
    calc a = a * (max w q / b) ^ m * (b / max w q) ^ m := e
      _ ≤ N * (b / max w q) ^ m := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc a ^ (2 / m : ℝ) ≤ (N * (b / max w q) ^ m) ^ (2 / m : ℝ) :=
        Real.rpow_le_rpow ha h4 (by positivity)
    _ = N ^ (2 / m : ℝ) * (b / max w q) ^ (2 : ℝ) := by
        rw [Real.mul_rpow hN (by positivity), ← Real.rpow_natCast_mul (by positivity)]
        congr 2
        field_simp
    _ = N ^ (2 / m : ℝ) * b ^ 2 * (max w q)⁻¹ ^ 2 := by
        rw [Real.rpow_two]; ring

theorem v260819 {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 1 ≤ f i) {a : ι}
    (ha : a ∈ S) : f a ≤ ∏ i ∈ S, f i := by
  have h0 : ∀ i ∈ S, 0 ≤ f i := fun i hi => le_trans zero_le_one (hf i hi)
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg h0), ENNReal.ofReal_prod_of_nonneg h0]
  exact Finset.single_le_prod (fun i hi => ENNReal.one_le_ofReal.mpr (hf i hi)) ha

end w086072

theorem w086072 : w284706 := by
  intro _ hW hD m M N δ hm hδ
  obtain ⟨c0, hc0⟩ := hD (N : ℝ) δ hδ
  set C : ℝ := max c0 0 with hC
  refine ⟨max 1 ((N : ℝ) ^ (2 / m : ℝ) * M * M * C), le_max_left _ _, ?_⟩
  intro F K _ _ _ _ hK σ τ s H Z hτ w512847 hcell w604799
  let φ : K × K × F → ℂ → ENNReal := fun z => (Metric.closedBall (0 : ℂ) N).indicator
    (fun w => ENNReal.ofReal ((max ‖w‖ ‖σ z.2.2‖)⁻¹ ^ 2))
  let f : K × K × F → ℂ → ENNReal := fun z T =>
    ∑' χ : {χ : v106995 K σ // χ.1 τ = T}, ‖χ.1.1 z.2.1‖ₑ ^ 2 * φ z (χ.1.1 z.1)
  have hφ : ∀ z, Measurable (φ z) := fun z =>
    (ENNReal.measurable_ofReal.comp
      ((measurable_norm.max measurable_const).inv.pow_const 2)).indicator
      Metric.isClosed_closedBall.measurableSet
  have w937041 : ∀ z ∈ Z, Measurable (f z) ∧
      ∫⁻ T, f z T ≤ Module.finrank (IntermediateField.adjoin F {z.1}) K * ∫⁻ w, φ z w :=
    fun z hz => hW F K hK σ τ z.1 z.2.1 (φ z) (f z) hτ (hcell z hz).2.1 (hcell z hz).1 (hφ z)
      (fun _ => rfl)
  set A : ℝ := (N : ℝ) ^ (2 / m : ℝ) with hA
  have w167635 : ∀ χ : v106995 K σ, ‖χ.1 s‖ₑ ^ (2 / m : ℝ) ≤
      ∑ z ∈ Z, ENNReal.ofReal A * (‖χ.1 z.2.1‖ₑ ^ 2 * φ z (χ.1 z.1)) := by
    intro χ
    obtain ⟨z, hz, h1, h2, h3⟩ := w604799 χ
    refine le_trans ?_ (Finset.single_le_sum (f := fun z =>
      ENNReal.ofReal A * (‖χ.1 z.2.1‖ₑ ^ 2 * φ z (χ.1 z.1))) (fun _ _ => bot_le) hz)
    have hg : χ.1 (algebraMap F K z.2.2) = σ z.2.2 := by
      rw [← RingHom.comp_apply, χ.2]
    have hd : χ.1 z.2.1 ≠ 0 := (map_ne_zero χ.1).mpr (hcell z hz).2.1
    have hq : σ z.2.2 ≠ 0 := (map_ne_zero σ).mpr (hcell z hz).2.2.2.1
    simp only [Set.mem_ofPred_eq, map_mul, map_pow, map_div₀, norm_mul, norm_pow, norm_div, hg]
      at h1 h2 h3
    have w660186 : χ.1 z.1 ∈ Metric.closedBall (0 : ℂ) N := mem_closedBall_zero_iff.mpr h1
    simp only [φ, Set.indicator_of_mem w660186]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact w086072.w131251 hm (norm_nonneg _) (norm_pos_iff.mpr hd)
      (norm_pos_iff.mpr hq) h2 h3
  set P : ℝ := ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ with hP
  have h1P : ∀ z ∈ Z, 1 ≤ (max 1 ‖σ z.2.2‖⁻¹) ^ δ := fun z _ =>
    Real.one_le_rpow (le_max_left _ _) hδ.le
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun z hz => le_trans zero_le_one (h1P z hz)
  have w819175 : 0 ≤ C := le_max_right _ _
  have w671926 : 0 ≤ A := by positivity
  have w869976 : ∀ z ∈ Z, ∫⁻ T, f z T ≤ (M : ENNReal) * ENNReal.ofReal (C * P) := by
    intro z hz
    have hq : 0 < ‖σ z.2.2‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (hcell z hz).2.2.2.1)
    refine le_trans (w937041 z hz).2 (mul_le_mul' ?_ ?_)
    · exact_mod_cast (hcell z hz).2.2.1
    · rw [MeasureTheory.lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine le_trans (hc0 _ hq) (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (le_max_left _ _) (w086072.v260819 Z _ h1P hz)
        (le_trans zero_le_one (h1P z hz)) w819175
  calc w588337 σ m s τ
      = ∫⁻ T, ∑' χ : {χ : v106995 K σ // χ.1 τ = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ) :=
        rfl
    _ ≤ ∫⁻ T, ∑ z ∈ Z, ENNReal.ofReal A * f z T := by
        refine MeasureTheory.lintegral_mono fun T => ?_
        simp only [f, ← ENNReal.tsum_mul_left]
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact ENNReal.tsum_le_tsum fun χ => w167635 χ.1
    _ = ∑ z ∈ Z, ENNReal.ofReal A * ∫⁻ T, f z T := by
        rw [MeasureTheory.lintegral_finsetSum _ fun z hz => (w937041 z hz).1.const_mul _]
        exact Finset.sum_congr rfl fun z hz => MeasureTheory.lintegral_const_mul _ (w937041 z hz).1
    _ ≤ ∑ z ∈ Z, ENNReal.ofReal A * ((M : ENNReal) * ENNReal.ofReal (C * P)) :=
        Finset.sum_le_sum fun z hz => by gcongr; exact w869976 z hz
    _ = (Z.card : ENNReal) * (ENNReal.ofReal A * ((M : ENNReal) * ENNReal.ofReal (C * P))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ENNReal) * (ENNReal.ofReal A * ((M : ENNReal) * ENNReal.ofReal (C * P))) :=
        by gcongr
    _ = ENNReal.ofReal (A * M * M * C * P) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (max 1 ((N : ℝ) ^ (2 / m : ℝ) * M * M * C) * P) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0)

end w439130.w285463.v861911
