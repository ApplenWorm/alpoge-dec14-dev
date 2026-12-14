module

public import P.M94065
public import P.M81603

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w562864
open v747052 v747052.Sub

theorem w437863 {L : Type*} [w694147 L] (x : w560912 L) (c : ℝ) :
    IntegrableOn (fun a => v296260 L - val (x.step a)) (Iio c) := by
  have hmono : Monotone fun a => v296260 L - val (x.step a) := fun a b h =>
    sub_le_sub_left (w560912.w472769 (x.anti h)) _
  refine IntegrableOn.mono_set (IntegrableOn.union ?_
      ((hmono.monotoneOn _).integrableOn_isCompact isCompact_Icc))
    fun a (ha : a < c) => (lt_or_ge a (-1)).imp id fun h => ⟨h, ha.le⟩
  refine Integrable.mono' (x.w394606.mono_set (Iio_subset_Iio (by norm_num))).norm
    hmono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a (ha : a < -1)
  rw [norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

theorem w745917 {M : w322504.{0} ℚ} {σ κ : Type} [Fintype σ] [DecidableEq σ] (v : Matrix σ κ ℤ)
    (U : κ → M.Sub Unit) (e : σ → κ) (he : ∀ j j', v j' (e j) = if j' = j then 1 else 0) :
    w322504.w553964 (⊤ : M.Sub σ) - w322504.w553964 (w104239 v U) ≤ ∑ j, (M.v296260 - w322504.w553964 (U (e j))) := by
  have hj : ∀ j, M.v296260 - w322504.w553964 (U (e j)) = (M.rel ⊤ (U (e j))).toReal :=
    fun j => (w322504.w462199 le_top).symm
  simp_rw [hj, ← w322504.w462199 (le_top : w104239 v U ≤ ⊤),
    ← ENNReal.toReal_sum fun _ _ => w322504.w306537 _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => w322504.w306537 _ _) ?_
  have hT : (⊤ : M.Sub σ) = w270753 (1 : Matrix σ σ ℚ) fun _ => ⊤ := by
    rw [w889764, v747052.Sub.w594939]
  rw [hT]
  refine w743785 M.tow924590 1 (fun _ => ⊤) (fun j => U (e j)) fun j => ?_
  rw [w104239]
  convert le_iSup (fun i => v747052.Sub.v345744 (fun j' => ((v j' i : ℤ) : ℚ)) (U i)) (e j) using 2
  funext m
  simp [he, Matrix.one_apply]

section real
variable {f : ℝ → ℝ} {m : ℝ}

theorem w751447 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (Integrable fun β => Real.exp (a * β) * if β < 0 then m else 0) ∧
      a * ∫ β, (Real.exp (a * β) * if β < 0 then m else 0) = m := by
  have h : (fun β => Real.exp (a * β) * if β < 0 then m else 0) =
      (Iio 0).indicator fun β => m * Real.exp (a * β) := by
    funext β; by_cases hβ : β < 0 <;> simp [indicator, hβ, mul_comm]
  rw [h, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio,
    integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic ha, mul_zero,
    Real.exp_zero]
  exact ⟨((integrableOn_exp_mul_Iic ha 0).mono_set Iio_subset_Iic_self).const_mul m,
    by field_simp⟩

theorem w471257 (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (high : Integrable fun β => Real.exp β * f β) (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => ∫ β, Real.exp (1 / L * β) * (f β - if β < 0 then m else 0)) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β => Real.exp β * f β + (Iio 0).indicator (fun β => m - f β) β)
    (Eventually.of_forall fun L => ((measurable_const.mul measurable_id).exp.mul
      (hf.sub (Measurable.ite measurableSet_Iio measurable_const
        measurable_const))).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun β => ?_)
    (high.add ((integrable_indicator_iff measurableSet_Iio).2 low))
    (Eventually.of_forall fun β => ?_)
  · have w859765 : 0 ≤ β → 1 / (L : ℝ) * β ≤ β := fun hβ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · simpa using hβ
      · exact mul_le_of_le_one_left hβ (div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity))
    by_cases hβ : β < 0
    · simp only [hβ, if_true, indicator, mem_Iio, norm_mul, Real.norm_eq_abs, Real.abs_exp,
        abs_of_nonpos (sub_nonpos.2 (hm β))]
      have h1 : Real.exp (1 / L * β) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ.le)
      nlinarith [Real.exp_pos β, Real.exp_pos (1 / L * β), h₀ β, hm β]
    · simp only [hβ, if_false, indicator, mem_Iio, sub_zero, add_zero, norm_mul, Real.norm_eq_abs,
        Real.abs_exp, abs_of_nonneg (h₀ β)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (w859765 (not_lt.1 hβ))) (h₀ β)
  · convert ((tendsto_one_div_atTop_nhds_zero_nat.mul_const β).rexp.mul_const
      (f β - if β < 0 then m else 0)) using 2
    simp

theorem w457222 {J : ℕ → ℝ} {J₀ : ℝ} (hm : 0 < m) (w513829 : Tendsto J atTop (𝓝 J₀)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (m + 1 / L * J L) - Real.log m))) atTop (𝓝 J₀) := by
  have h0 : Tendsto (fun L : ℕ => 1 / (L : ℝ) * J L) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.mul w513829
  have hg : Tendsto (fun L : ℕ => (L : ℝ) * (1 / L * J L / m)) atTop (𝓝 (J₀ / m)) :=
    (w513829.div_const m).congr' <| (eventually_ne_atTop 0).mono fun L hL => by
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
      field_simp
  have e : m * (J₀ / m) = J₀ := by field_simp
  have := (Real.tendsto_nat_mul_log_one_add_of_tendsto hg).const_mul m
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [h0.eventually (lt_mem_nhds (neg_lt_zero.2 hm))] with L hL
  rw [← Real.log_div (ne_of_gt (by linarith)) hm.ne', add_div, div_self hm.ne']

theorem w270382 {V : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (hV : ∀ a > 0, (Integrable fun β => Real.exp (a * β) * f β) ∧
      V a = ∫ β, a * Real.exp (a * β) * f β)
    (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (V (1 / L)) - Real.log m))) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  have hm0 : 0 ≤ m := (h₀ 0).trans (hm 0)
  rcases hm0.eq_or_lt with rfl | hpos
  · have : ∀ β, f β = 0 := fun β => le_antisymm (hm β) (h₀ β)
    simp [this]
  have key : ∀ a > 0, V a = m + a * ∫ β, Real.exp (a * β) * (f β - if β < 0 then m else 0) := by
    intro a ha
    obtain ⟨hi, w573381⟩ := hV a ha
    obtain ⟨hw, hw'⟩ := w751447 ha m
    simp_rw [mul_sub]
    rw [integral_sub hi hw, w573381, mul_sub, hw']
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    ring
  have high : Integrable fun β => Real.exp β * f β := by simpa using (hV 1 one_pos).1
  refine (w457222 hpos (w471257 hf h₀ hm high low)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [key _ (by positivity)]
end real

end w357961.v174784.w562864
