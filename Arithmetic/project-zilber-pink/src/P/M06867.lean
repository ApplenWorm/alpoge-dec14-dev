module
public import P.M64688

@[expose] public section

namespace w883580

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a w568087 B top : ℝ}

private theorem w755643 {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem w346007 : Measurable w155627 := by
  unfold w155627
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem w562046 {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem w379512 {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, w155627 (ν / c) = c * w873176 (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := w155627) hc.ne', zero_div, smul_eq_mul]
  rfl

structure w286504 (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  w067287 : 1 / 2 ≤ r
  r_le : r ≤ 2
  w251324 : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  w146300 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  w994545 : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  w897022 : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  w749041 : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  w414582 : Measurable F
  w026244 : Antitone t
  w500977 : ∀ μ, 0 ≤ t μ
  w318159 : ∀ μ, t μ ≤ n
  w489440 : ∀ μ, top ≤ μ → t μ = 0
  w138912 : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  w792478 : 0 < j₀
  w120203 : j₀ ≤ r * a
  w449399 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem w474782 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : w286504 r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have w560380 : 0 < vr := lt_of_lt_of_le one_pos h.w449399
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.w489440 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' w560380.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.w251324 _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.w489440 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' w560380.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.w251324 _ h'')]
      exact h.w749041 (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.w500977 (vr * μ)]) (h.w251324 _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.w251324 _ le_rfl)
        _ ≤ μ' * F μ' := h.w749041 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.w026244 (mul_le_mul_of_nonneg_left hle w560380.le)
    linarith

theorem w841672 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : w286504 r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, w373281⟩ := hμ
  have w261015 : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.w138912 _ ⟨hj, w373281⟩
    · rw [max_eq_right hj]
      exact le_trans (h.w138912 _ ⟨le_rfl, h.w120203⟩) (h.w026244 hj)
  have htv : t (vr * μ) ≤ t μ := h.w026244 (le_mul_of_one_le_left hμ0.le h.w449399)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem w686001 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : w286504 r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.w251324 _ hmax
  have w773673 : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.w500977 (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left w773673 hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.w146300 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left w773673 hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.w994545 _ hmax

theorem w873685 (h : ∀ α, w286504 (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (w546330 : 0 ≤ w568087) (w320241 : w568087 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * w568087 * w155627 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * w568087 * w155627 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * w568087 + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * w568087 * (w155627 (μ / w) - w155627 (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have w095346 : 0 < j₀ := (h α₀).w792478
  have w560380 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).w449399
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).w067287
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have w595136 : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have w988464 : 0 ≤ S * w568087 := mul_nonneg hS0 w546330
  have w020744 : S * w568087 * (12 * (j₀ / w)) ≤ 12 * S := by
    have : w568087 * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact w320241
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have w866320 : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ w866320.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).w897022 _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).w067287]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have w263971 := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * w568087 * w155627 (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).w318159 _) (hr0 α).le
      have hG := w895735 (div_pos (mul_pos w560380 hμ) hw)
      have w911673 : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * w568087 * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * w568087 * (6 * (vr * μ / w)) ≤ S * w568087 * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * w568087 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := w020744
      have w376869 := mul_le_mul_of_nonneg_left hG w988464
      linarith
  have hG' : S * w568087 * w155627 (μ / w) - 12 * S ≤ S * w568087 * w155627 (μ' / w) := by
    by_cases w009678 : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left w009678]
      linarith
    · push_neg at w009678
      rw [hμ', max_eq_right w009678.le]
      have w417284 := w895735 (div_pos (mul_pos two_pos w095346) hw)
      have w688451 := w735965 (div_pos hμ hw)
      have w376869 := mul_le_mul_of_nonneg_left w417284 w988464
      have w004267 := mul_le_mul_of_nonneg_left w688451 w988464
      have w754179 : S * w568087 * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * w568087 * (6 * (2 * j₀ / w)) = S * w568087 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := w020744
      linarith
  nlinarith

theorem w285534 (h : ∀ α, w286504 (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (w546330 : 0 ≤ w568087) (w320241 : w568087 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * w568087 * w155627 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * w568087 * w155627 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * w568087 + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * w568087 * a * (w873176 (m ^ 2 / P) / m ^ 2 -
        w873176 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have w560380 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).w449399
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).w067287
  have ha0 : 0 < a := by rw [ha]; positivity
  have w055743 : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have w988464 : 0 ≤ (∑ α, r α) * w568087 := mul_nonneg hS0 w546330
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le w055743.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((w562046 (h α).w414582 (h α).w026244 j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine w755643 (C := r α * m) (hgm α) fun ν hν => ?_
    have w923854 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := w686001 (h α) w923854
    have w190203 : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 w923854.le
    have w094685 : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ w923854]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le w190203)]
    exact mul_le_mul_of_nonneg_left w094685 (hr0 α).le
  have w394784 : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |w155627 (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (w750538 hpos)]
    exact w735965 hpos
  have w498175 : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => w155627 (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le w055743.le).2
      (w755643 (w346007.comp
        ((measurable_const.mul measurable_id).div_const w)) (w394784 k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * w568087 * (w155627 (1 * ν / w) - w155627 (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have w467514 : IntervalIntegrable L volume 0 (a / P) :=
    (((w498175 1 one_pos).sub (w498175 vr w560380)).const_mul _).sub intervalIntegrable_const
  have w096062 : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * w568087 * (w * w873176 (a / P / w) -
      (w / vr) * w873176 (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((w498175 1 one_pos).sub (w498175 vr w560380)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (w498175 1 one_pos) (w498175 vr w560380), intervalIntegral.integral_const]
    simp only [e1, e2, w379512 hw, w379512 (div_pos hw w560380),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le w055743.le).1 w467514)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := w873685 h hw w546330 w320241 hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le w055743.le, w096062, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have w694113 : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have w033666 : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [w694113, w033666] at hmono
  have w574061 : (∑ α, r α) * w568087 * a * (w873176 (m ^ 2 / P) / m ^ 2 -
        w873176 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * w568087 * (w * w873176 (m ^ 2 / P) -
        (w / vr) * w873176 (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [w574061]
  exact hmono

end w883580
