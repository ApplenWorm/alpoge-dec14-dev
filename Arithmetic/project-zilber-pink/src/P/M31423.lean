module

public import P.M69870
public import P.M01645
public import P.M86313

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime]

theorem w893073 (hW : w356041) {n : ℕ} {T w139207 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ w139207)
    (hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (w328243 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.w521941 p n ((Function.update (Function.update A α (A α - Cone.w518974 k (A α) (A γ))) γ
        (A γ + Cone.w518974 k (A α) (A γ))) β) (A β)) ≤ 2 * w139207 * T := by
  set s := Cone.w518974 k (A α) (A γ) with w333378
  set A' := Function.update (Function.update A α (A α - s)) γ (A γ + s) with w469233
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w094699 : 0 < hi := lt_of_lt_of_le hlo hlh
  have w536209 : 0 < w139207 := lt_of_lt_of_le w094699 hhi
  set cc : ℝ := hi / (k : ℝ) ^ 2 with w981376
  have w667389 : 0 ≤ cc := div_nonneg w094699.le (sq_nonneg _)
  have w167635 : ∀ i μ, (s i μ : ℝ) ≠ 0 → lo ≤ μ ∧ μ ≤ hi ∧ (s i μ : ℝ) = μ / k := by
    intro i μ h
    have w713276 : A α i μ ≠ A γ i μ := by
      intro he; apply h; simp [w333378, Cone.w518974, he]
    have hg : (A α i μ : ℝ) - A γ i μ ≠ 0 := sub_ne_zero.mpr (NNReal.coe_injective.ne w713276)
    obtain ⟨⟨h1, h2⟩, -, -⟩ := w328243 i μ hg
    refine ⟨h1, h2, ?_⟩
    simp only [w333378, Cone.w518974, if_neg w713276, NNReal.coe_div,
      Real.coe_toNNReal _ (hlo.le.trans h1), NNReal.coe_natCast]
  have hw : ∀ i μ (x : ℝ), 0 ≤ x → x ≤ s i μ → μ⁻¹ * x ^ 2 ≤ (Set.Icc lo hi).indicator (fun _ => cc) μ := by
    intro i μ x hx0 hxs
    by_cases h : (s i μ : ℝ) = 0
    · have hx : x = 0 := le_antisymm (h ▸ hxs) hx0
      rw [hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => w667389) μ
    · obtain ⟨h1, h2, h3⟩ := w167635 i μ h
      have hμ : 0 < μ := hlo.trans_le h1
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, h2⟩)]
      have hxk : x ≤ μ / k := h3 ▸ hxs
      calc μ⁻¹ * x ^ 2 ≤ μ⁻¹ * (μ / k) ^ 2 := by gcongr
        _ = μ / (k : ℝ) ^ 2 := by field_simp
        _ ≤ cc := by rw [w981376]; gcongr
  have hconv : ∀ g : ℝ → ℝ, ∫ μ, g μ ∂w099946 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
    intro g
    have hm : w099946 p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
        (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
    rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
      (measurable_real_toNNReal.comp measurable_inv)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (zero_le_one.trans hμ.1))]
  set J : ℝ := ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc lo hi).indicator (fun _ => cc) μ with w087727
  have hD : ∀ (f g : ℝ → ℝ≥0) (i : ℕ), (∀ μ, |(f μ : ℝ) - g μ| ≤ s i μ) → w357961.w560388.w629832 p f g ≤ J := by
    intro f g i hfg
    show ∫ μ, ((f μ : ℝ) - g μ) ^ 2 ∂w099946 p ≤ J
    rw [hconv, w087727]
    refine MeasureTheory.integral_mono_of_nonneg ?_
      ((MeasureTheory.integrable_const cc).indicator measurableSet_Icc) ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with μ hμ
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hμ.1)) (sq_nonneg _)
    · filter_upwards with μ
      rw [← sq_abs]
      exact hw i μ _ (abs_nonneg _) (hfg μ)
  have w513829 : J ≤ hi ^ 2 / (k : ℝ) ^ 2 := by
    rw [w087727, MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
    calc MeasureTheory.volume.real (Set.Icc lo hi ∩ Set.Ico 1 (p : ℝ)) * cc ≤ (hi - lo) * cc := by
          gcongr
          calc _ ≤ MeasureTheory.volume.real (Set.Icc lo hi) := MeasureTheory.measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
            _ = hi - lo := Real.volume_real_Icc_of_le hlh
      _ ≤ hi * cc := by gcongr; linarith
      _ = hi ^ 2 / (k : ℝ) ^ 2 := by rw [w981376]; ring
  have w400898 : A' γ = A γ + s := by rw [w469233, Function.update_self]
  have w195197 : A' α = A α - s := by rw [w469233, Function.update_of_ne hαγ, Function.update_self]
  have w835574 : ∀ β, β ≠ α → β ≠ γ → A' β = A β := by
    intro β hβα w223819; rw [w469233, Function.update_of_ne w223819, Function.update_of_ne hβα]
  have w868557 : ∀ i μ, |(w883580.v036057 p ((A α - s) i) μ : ℝ) - w883580.v036057 p (A α i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply]
      have h1 : ((A α i μ - s i μ : ℝ≥0) : ℝ) ≤ A α i μ := NNReal.coe_le_coe.mpr tsub_le_self
      have h2 : (A α i μ : ℝ) ≤ ((A α i μ - s i μ : ℝ≥0) : ℝ) + s i μ := by exact_mod_cast le_tsub_add
      exact abs_le.mpr ⟨by linarith, by linarith [NNReal.coe_nonneg (s i μ)]⟩
    · simp [w883580.v036057, hμ]
  have w185202 : ∀ i μ, |(w883580.v036057 p ((A γ + s) i) μ : ℝ) - w883580.v036057 p (A γ i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.add_apply]
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [w883580.v036057, hμ]
  have hsum : ∑ β, Cone.w521941 p n (A' β) (A β) ≤ 2 * (n * J) := by
    calc ∑ β, Cone.w521941 p n (A' β) (A β)
        ≤ ∑ β, ((if β = α then (n : ℝ) * J else 0) + (if β = γ then (n : ℝ) * J else 0)) := by
          refine Finset.sum_le_sum fun β _ => ?_
          by_cases w223819 : β = γ
          · rw [w223819, if_neg (Ne.symm hαγ), if_pos rfl, zero_add, w400898]
            calc Cone.w521941 p n (A γ + s) (A γ) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (w185202 i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          by_cases hβα : β = α
          · rw [hβα, if_pos rfl, if_neg hαγ, add_zero, w195197]
            calc Cone.w521941 p n (A α - s) (A α) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (w868557 i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [if_neg hβα, if_neg w223819, add_zero, w835574 β hβα w223819]
            exact le_of_eq (by simp [Cone.w521941, w357961.w560388.w629832])
      _ = 2 * (n * J) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have w800614 : 1 / 2 ≤ Real.log p :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hp2)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (n : ℝ) ≤ 2 * T ^ 2 := by nlinarith
  have hX : 0 ≤ 2 * w139207 * T / k := div_nonneg (by nlinarith) w532320.le
  have hfin : ∑ β, Cone.w521941 p n (A' β) (A β) ≤ (2 * w139207 * T / k) ^ 2 := by
    have w659220 : hi ^ 2 ≤ w139207 ^ 2 := pow_le_pow_left₀ w094699.le hhi 2
    have hnB : 2 * (n : ℝ) * w139207 ^ 2 ≤ 2 ^ 2 * w139207 ^ 2 * T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg w139207); nlinarith
    calc ∑ β, Cone.w521941 p n (A' β) (A β) ≤ 2 * (n * J) := hsum
      _ ≤ 2 * (n * (hi ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ ≤ 2 * (n * (w139207 ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ = (2 * (n : ℝ) * w139207 ^ 2) / (k : ℝ) ^ 2 := by ring
      _ ≤ (2 ^ 2 * w139207 ^ 2 * T ^ 2) / (k : ℝ) ^ 2 := by gcongr
      _ = (2 * w139207 * T / k) ^ 2 := by rw [div_pow]; ring
  calc (k : ℝ) * √(∑ β, Cone.w521941 p n (A' β) (A β)) ≤ k * √((2 * w139207 * T / k) ^ 2) := by gcongr
    _ = k * (2 * w139207 * T / k) := by rw [Real.sqrt_sq hX]
    _ = 2 * w139207 * T := by field_simp

end w883580
