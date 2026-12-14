module

public import P.M74365

@[expose] public section

namespace w387988.w304991

open MeasureTheory Set Real

private theorem w871975 (r δ : ℝ) (hδ : 0 ≤ δ) :
    volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ⊆ Icc (-(r + δ)) (-r) ∪ Icc r (r + δ) := by
    rintro b ⟨h₁, h₂⟩
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h₁ h₂
      exact Or.inr ⟨h₁, h₂⟩
    · rw [abs_of_neg hb] at h₁ h₂
      exact Or.inl ⟨by linarith, by linarith⟩
  calc volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ}
      ≤ volume (Icc (-(r + δ)) (-r) ∪ Icc r (r + δ)) := measure_mono hsub
    _ ≤ volume (Icc (-(r + δ)) (-r)) + volume (Icc r (r + δ)) := measure_union_le _ _
    _ = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf

private theorem w946421 {a X : ℝ} (hX : 0 < X) (ha : a < 0) (w093696 : X ≤ |a| ^ 3) :
    volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ≤
      ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by
  have habs : 0 < |a| := abs_pos.mpr ha.ne
  set s := |a| ^ ((3 : ℝ) / 2) with w333378
  have hs : 0 < s := rpow_pos_of_pos habs _
  have w344415 : s ^ 2 = |a| ^ 3 := by
    rw [w333378, ← rpow_natCast, ← rpow_mul habs.le]; norm_num
  have w570746 : a ^ 3 = -|a| ^ 3 := by rw [abs_of_neg ha]; ring
  set δ := X / 9 * |a| ^ (-(3 : ℝ) / 2) with w276276
  have w006139 : δ * s = X / 9 := by
    rw [w276276, w333378, mul_assoc, ← rpow_add habs]; norm_num
  have hδ : 0 ≤ δ := by positivity
  set c := (4 * |a| ^ 3 - X) / 27 with w215133
  have hc : 0 ≤ c := by rw [w215133]; linarith
  set r := √c with w125413
  have w367731 : r ^ 2 = c := sq_sqrt hc
  have hrs : s / 3 ≤ r := by
    rw [w125413, ← sqrt_sq (by positivity : 0 ≤ s / 3)]
    exact sqrt_le_sqrt (by rw [w215133, div_pow, w344415]; linarith)
  have hsub : {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ⊆ {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := by
    intro b hb
    rw [mem_ofPred_eq, w570746, abs_le] at hb
    refine ⟨?_, ?_⟩
    · rw [w125413, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by rw [w215133]; linarith)
    · rw [← sq_le_sq₀ (abs_nonneg b) (by positivity), sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hrs hδ, sq_nonneg δ]
  calc volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X}
      ≤ volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * δ) := w871975 r δ hδ
    _ = ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by rw [w276276]; ring_nf

private theorem w225851 {X z : ℝ} (hX : 0 ≤ X) (hz : 0 < z) :
    ∫⁻ a in Iic (-z), ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) =
      ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
  have w354342 : -(3 : ℝ) / 2 < -1 := by norm_num
  have w509957 : IntegrableOn (fun x : ℝ ↦ 2 * X / 9 * |x| ^ (-(3 : ℝ) / 2)) (Ioi z) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt w354342 hz).const_mul (2 * X / 9))
      (fun x hx ↦ by rw [abs_of_pos (hz.trans hx)]) measurableSet_Ioi
  have w000912 : IntegrableOn (fun a : ℝ ↦ 2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) (Iic (-z)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding fun x : ℝ ↦ -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simpa [Function.comp_def, neg_preimage, neg_Iic] using
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi w509957
  rw [← ofReal_integral_eq_lintegral_ofReal w000912
    (Filter.Eventually.of_forall fun a ↦ ?_), ← integral_comp_neg_Ioi]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ 2 * X / 9 * x ^ (-(3 : ℝ) / 2))
      (fun x hx ↦ by rw [abs_neg, abs_of_pos (hz.trans hx)]), integral_const_mul,
      integral_Ioi_rpow_of_lt w354342 hz]
    norm_num
    ring
  · simp only [Pi.zero_apply]
    positivity

theorem w011039 : w748023 := by
  intro σ hσ X Z hX hXZ
  have w512847 : 0 < Z := hX.trans_le hXZ
  set z := Z ^ ((1 : ℝ) / 3) with w287964
  have hz : 0 < z := rpow_pos_of_pos w512847 _
  have hz3 : z ^ 3 = Z := by
    rw [w287964, ← rpow_natCast, ← rpow_mul w512847.le]; norm_num
  set T := {p : ℝ × ℝ | p.1 ≤ -z ∧ |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X} with w921673
  have hTm : MeasurableSet T := by
    change MeasurableSet ({p : ℝ × ℝ | p.1 ≤ -z} ∩ {p | |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X})
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsub : {p : ℝ × ℝ | p ∈ w844503 σ X ∧ Z < |p.1| ^ 3} ⊆ T := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, h₃⟩
    have hD : |4 * a ^ 3 + 27 * b ^ 2| ≤ X := by
      rcases hσ with rfl | rfl
      · push_cast at h₁ h₂
        rw [abs_of_pos (by linarith)]; linarith
      · push_cast at h₁ h₂
        rw [abs_of_neg (by linarith)]; linarith
    have ha : a < 0 := by
      by_contra! ha
      rw [abs_of_nonneg ha] at h₃
      rw [abs_le] at hD
      nlinarith [sq_nonneg b]
    have hza : z < |a| := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg a) (hz3 ▸ h₃)
    exact ⟨by rw [abs_of_neg ha] at hza; linarith, hD⟩
  have w908846 : ∀ a : ℝ, volume (Prod.mk a ⁻¹' T) ≤
      (Iic (-z)).indicator (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := by
    intro a
    by_cases ha : a ≤ -z
    · rw [indicator_of_mem (show a ∈ Iic (-z) from ha)]
      have w093696 : X ≤ |a| ^ 3 := by
        rw [abs_of_neg (by linarith)]
        nlinarith [pow_le_pow_left₀ hz.le (show z ≤ -a by linarith) 3]
      refine le_trans (measure_mono fun b hb ↦ hb.2) (w946421 hX (by linarith) w093696)
    · rw [indicator_of_notMem (show a ∉ Iic (-z) from ha)]
      simp [w921673, ha]
  calc volume {p : ℝ × ℝ | p ∈ w844503 σ X ∧ Z < |p.1| ^ 3}
      ≤ volume T := measure_mono hsub
    _ = ∫⁻ a, volume (Prod.mk a ⁻¹' T) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    _ ≤ ∫⁻ a, (Iic (-z)).indicator
          (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := lintegral_mono w908846
    _ = ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
      rw [lintegral_indicator measurableSet_Iic, w225851 hX.le hz]
    _ ≤ ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6)) := by
      have w023101 : z ^ (-(1 : ℝ) / 2) = Z ^ (-(1 : ℝ) / 6) := by
        rw [w287964, ← rpow_mul w512847.le]; norm_num
      rw [w023101]
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [rpow_nonneg w512847.le (-(1 : ℝ) / 6)])

end w387988.w304991
