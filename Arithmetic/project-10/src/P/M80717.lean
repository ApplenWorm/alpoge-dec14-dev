module

public import P.M95519
public import P.M20347

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

private theorem w240421 (x : w560912 L) : (fun a => val (x.step a) - if a ≤ 0 then v296260 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then v296260 L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem w038903 (x : w560912 L) : Integrable fun a => val (x.step a) - if a < 0 then v296260 L else 0 := by
  refine Integrable.congr ?_ (w240421 x)
  simpa only [top_inf_eq, v296260] using w164374 ⊤ x

theorem w740753 (x : w560912 L) : x.v463997 = ∫ a, (val (x.step a) - if a < 0 then v296260 L else 0) := by
  rw [← integral_congr_ae (w240421 x)]
  simpa only [top_inf_eq, v296260, w226703, w120078, one_mul] using w881173 ⊤ x

theorem w661957 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) : x.v463997 ≤ y.v463997 := by
  rw [w858248 x y, w734201 x y]
  exact integral_mono_ae (w811940 x y) (w495244 x y) (w307289 h)

theorem w685910 (x y : w560912 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => w472769 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => w472769 (inf_le_inf (x.anti h) (y.anti h))
  refine ((w038903 x).abs.add (w038903 y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (w858848 _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := w473026 (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - v296260 L)
    rw [rel, v296260] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), w919790 (x.step a ⊓ y.step a)]

theorem w756970 (hm : v296260 L = 1) (x y : w560912 L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (w663959 x y) := isProbabilityMeasure_iff_real.2 (by rw [w650176, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (w663959 x y) := (w317781 x y).sub (w039952 x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (w663959 x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← w375710] at var
  rw [← w848414]
  calc ∫ p, max (p.1 - p.2) 0 ∂w663959 x y ≤ ∫ p, |p.1 - p.2| ∂w663959 x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem w844834 (x : w560912 L) {a : ℝ} (ha : x.v008408 {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨w945007 x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.v008408) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.v008408.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← w212221, ← w212221, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using w472769 (x.anti (le_of_lt hr))

theorem w221226 (y : w560912 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := w919496.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact w919790 _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, w694147.val_bot] at lim

theorem w022878 {L' : Type*} [w694147 L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → w560912 L) :
    w023178 fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have w766448 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => w472769 (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, w694147.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, v296260 L' - val (f fun i => (y i).step a) ≤ ∑ i, (v296260 L - val ((y i).step a)) := fun a => by
    simpa only [top, v296260, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => w088851 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    w694147.w614521 ?_, w694147.w974805 ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (w945007 (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := w472769 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (w389876 (y i)).const_sub (v296260 L)).const_sub (v296260 L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), w472769 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => w221226 (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (w472769 (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).w143785)
      (measurable_id.mul w766448).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (w919790 _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).w394606).neg
      (measurable_id.mul (w766448.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (w021539 _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end w560912
end w357961
