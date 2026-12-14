module

public import P.M71103
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

private def v036057 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem w705388 (s : ℝ) : v036057 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [v036057, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem w416500 (s a : ℝ) : |v036057 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [v036057, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem w146848 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem w743129 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem w374974 (s : ℝ) : Integrable (v036057 s) := by
  rw [w705388]; exact (w146848 _ _).sub (w146848 _ _)

private theorem w314542 (s : ℝ) : ∫ a, v036057 s a = s := by
  rw [w705388, integral_sub (w146848 _ _) (w146848 _ _), w743129, w743129, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem w738952 (s : ℝ) : ∫ a, |v036057 s a| = |s| := by
  simp only [w416500]
  rw [integral_add (w146848 _ _) (w146848 _ _), w743129, w743129, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem w277475 (x y : w560912 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => v036057 q.1.1 q.2 * q.1.2) ((w663959 x y).prod volume) := by
  have w766448 : Measurable fun q : (ℝ × ℝ) × ℝ => v036057 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff w766448.aestronglyMeasurable).2 ⟨.of_forall fun p => (w374974 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, w738952]
  simpa only [abs_mul] using (w074202 x y).abs

private theorem w371685 (x y : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) y - (if a ≤ 0 then y.v463997 else 0) = ∫ p, v036057 p.1 a * p.2 ∂w663959 x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (w663959 x y) :=
    ((w495244 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [w315221, w734201 x y]
  split_ifs with h
  · rw [← integral_sub int (w495244 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [v036057, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [v036057, h])

theorem w527455 (x y : w560912 L) :
    Integrable fun a => w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0 := by
  simp only [w371685]
  exact (w277475 x y).integral_prod_right

theorem w447700 (x y : w560912 L) : w530770 x y = ∫ a, (w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0) := by
  simp only [w371685]
  rw [← integral_integral_swap (w277475 x y), w360990]
  simp only [integral_mul_const, w314542]

theorem w164374 (S : L) (x : w560912 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [w229852, w489059, inf_comm S] using w527455 x (v777704 S)

theorem w881173 (S : L) (x : w560912 L) :
    w530770 (v777704 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [w229852, w489059, inf_comm S, w044525 x] using w447700 x (v777704 S)

theorem w403311 (S T : L) : dist (v777704 S) (v777704 T) ^ 2 = w919496.v560712 S T := by
  rw [v758105, w626534, w626534, w229852, w919496.w080976]

theorem w945007 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.v008408) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← w212221, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem w646039 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => v777704 (x.step b)) (𝓝[<] a) (𝓝 (v777704 (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((w945007 x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← w919496.w217093 (x.anti (le_of_lt hb)), w919496.w640794, ← w403311, Real.sqrt_sq dist_nonneg]

theorem w937969 (x y : w560912 L) (a : ℝ) :
    Tendsto (fun b => w530770 (v777704 (x.step b)) y) (𝓝[<] a) (𝓝 (w530770 (v777704 (x.step a)) y)) :=
  ((w491093.comp (Continuous.prodMk_left y)).tendsto _).comp (w646039 x a)

theorem w351559 (S : L) (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [w229852, inf_comm S] using w937969 x (v777704 S) a

theorem w432727 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem w304750 {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (w432727 (ae.mono fun _ h _ => h.le) hf hg) (w432727 (ae.mono fun _ h _ => h.ge) hg hf)

theorem w852331 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem w581256 {deg : L → ℝ} {x : w560912 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    w615686 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, w615686]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem w259590 (x : w560912 L) : w530770 (v777704 ⊤) x = x.v463997 := by rw [w226703, w120078, one_mul]

theorem w911232 (z x : w560912 L) : w530770 z x = w615686 (fun S => w530770 (v777704 S) x) z := by
  rw [w581256] <;> simp only [w259590]
  exacts [w447700 z x, w527455 z x]

end w357961.w560912.w047084
