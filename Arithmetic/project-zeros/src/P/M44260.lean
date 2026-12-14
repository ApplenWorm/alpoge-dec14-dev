module

public import P.M82553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

theorem w061648 {w499190 : ℝ≥0} (w378092 : 0 < w499190) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (w455757 : U ⊆ Set.Ioc b (w499190 : ℝ)) (w294437 : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / w499190) = e ∧ 0 < v593690 (μ / w499190)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (w681963 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P w856897 : ℝ) (w815254 : 0 ≤ w856897) :
    (w499190 : ℝ) * P * (∫ μ in U, 1 / μ) + w856897 * w499190 * (∫ μ in U, v593690 (μ / w499190) / μ) ≤
      (∑ v, ((P + w856897) / 2 * (∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - w856897) / 2 * (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (w856897 * (∫ μ in U, μ / μ)) := by
  classical
  have w262360 : (0 : ℝ) < w499190 := by exact_mod_cast w378092
  have w789970 : ∀ v, 0 ≤ v599770 v := fun v => by fin_cases v <;> norm_num [v599770, A]
  have w609089 : ∑ v, v599770 v = 2 := by norm_num [v599770, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (w455757 hμ).1
  have hUI : U ⊆ Set.Icc b (w499190 : ℝ) := fun μ hμ => ⟨(w455757 hμ).1.le, (w455757 hμ).2⟩
  have w713276 : ∀ x ∈ Set.Icc b (w499190 : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (w499190 : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [w387158, Set.indicator_of_mem (w294437 hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (w789970 v), Real.coe_toNNReal _ hk]
  have w220781 : ∀ v, Set.EqOn (fun μ => (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [w812868, Set.indicator_of_mem (w294437 hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (w789970 v), Real.coe_toNNReal _ hk]
  have w105040 : Set.EqOn (fun μ => v593690 (μ / w499190) / μ)
      (fun μ => (μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ|) / w499190 / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (w499190 : ℝ) * (μ / w499190) = μ := by field_simp
    have hx : μ / w499190 - ∑ v, |v599770 v - (e v : ℝ) * (μ / w499190)| = (μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ|) / w499190 := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (w499190 : ℝ) * v599770 v - (e v : ℝ) * μ = w499190 * (v599770 v - (e v : ℝ) * (μ / w499190)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos w262360, eq_div_iff w262360.ne']
      ring
    have ht : 0 < μ / w499190 - ∑ v, |v599770 v - (e v : ℝ) * (μ / w499190)| := by
      unfold v593690 at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show v593690 (μ / w499190) / μ = (μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ|) / w499190 / 2 / μ
    unfold v593690
    rw [h1, max_eq_right ht.le, hx]
  have w167635 : ∀ μ ∈ U, μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ| ≤
        min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((w499190 : ℝ) * v599770 v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((w499190 : ℝ) * v599770 v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w681963 v) hμ0.le
      rcases le_total ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = w499190 * v599770 v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (w220781 v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) + max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 = w499190 * v599770 v := by
        rcases le_total ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) / μ + max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 / μ = w499190 * v599770 v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact w713276))
    · exact hint _ (by fun_prop (disch := exact w713276))
  have w666939 : ∑ v, ((∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * w499190 * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, w609089]
    ring
  have w573381 : ∀ v, (∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) / μ - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (w220781 v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact w713276))) (hint _ (by fun_prop (disch := exact w713276)))).symm
  have hR : ∑ v, ((∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => w573381 v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) / μ - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((w499190 : ℝ) * v599770 v) ((e' v : ℝ) * μ) - max ((w499190 : ℝ) * v599770 v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact w713276))
  have hB : 2 * (w499190 : ℝ) * (∫ μ in U, v593690 (μ / w499190) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU w105040, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact w713276))) (hint _ (by fun_prop (disch := exact w713276))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have w374607 : μ ≠ 0 := hμ0.ne'
      have w452776 : (w499190 : ℝ) ≠ 0 := w262360.ne'
      have heq : 2 * (w499190 : ℝ) * ((μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ|) / w499190 / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(w499190 : ℝ) * v599770 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (w167635 μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact w713276))
    · exact hint _ (by fun_prop (disch := exact w713276))
  have alg : ∀ (w774279 w648101 w707501 : ℝ) (w473227 w641319 : Fin 3 → ℝ), ∑ v, (w473227 v + w641319 v) = 2 * w499190 * w774279 →
      2 * (w499190 : ℝ) * w707501 + 2 * (δ : ℝ) * w648101 ≤ ∑ v, (w473227 v - w641319 v) →
      (w499190 : ℝ) * P * w774279 + w856897 * w499190 * w707501 ≤
        (∑ v, ((P + w856897) / 2 * w473227 v + (P - w856897) / 2 * w641319 v)) - δ * (w856897 * w648101) := by
    intro w774279 w648101 w707501 w473227 w641319 h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 w815254
    have h4 : P * ∑ v, (w473227 v + w641319 v) = P * (2 * w499190 * w774279) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ w666939 hB


end w920300.Filter.w108736
