module

public import P.M49636

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
variable {L : Type*} [w694147 L]

theorem w472769 {a b : L} (h : a ≤ b) : val a ≤ val b := w919496.w472769 h
theorem w919790 (a : L) : 0 ≤ val a := w694147.w919790 a
theorem w021539 (a : L) : val a ≤ v296260 L := w694147.w021539 a

instance (x y : w560912 L) : IsFiniteMeasure (w663959 x y) := (w254733 x y).choose_spec.1
instance (x : w560912 L) : IsFiniteMeasure x.v008408 := by unfold v008408; infer_instance

theorem w076839 (x y : w560912 L) (a b : ℝ) :
    (w663959 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (w254733 x y).choose_spec.2 a b

private theorem w491333 : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem w547461 : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem w389876 (y : w560912 L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (v296260 L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ w694147.w377091 hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => w472769 (hm k)) h

theorem w128269 (S : L) (y : w560912 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := w389876 y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (v296260 L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => w472769 le_sup_right) (fun _ => w021539 _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [w919496.w391512 S (y.step (-n))]

theorem w547726 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have w477261 : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, w491333⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq w477261 w477261, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone w547461 w547461, w491333, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem w562734 (x y : w560912 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : w663959 x y = μ :=
  w547726 fun a b => (w076839 x y a b).trans (h a b).symm

theorem w240448 (x y : w560912 L) : w663959 y x = (w663959 x y).map Prod.swap :=
  w562734 y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, w076839, inf_comm]

private theorem w958808 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem w229428 (x y : w560912 L) (a : ℝ) :
    (w663959 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := w958808 (w663959 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (w547461 k)
  rw [← prod_iUnion, w491333] at h
  exact tendsto_nhds_unique h
    ((w128269 (x.step a) y).congr fun _ => (w076839 x y a _).symm)

theorem w509481 (x y : w560912 L) (b : ℝ) :
    (w663959 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [w240448 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, w229428]

private theorem w704694 (x y : w560912 L) (a : ℝ) :
    ((w663959 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, w229428]

private theorem w189687 (x y : w560912 L) (b : ℝ) :
    ((w663959 x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, w509481]

theorem w212221 (x : w560912 L) (a : ℝ) : x.v008408.real (Ici a) = val (x.step a) := w704694 x x a

theorem w501527 (x : w560912 L) : x.v008408.real univ = v296260 L := by
  have h := w958808 x.v008408 w547461
  rw [w491333] at h
  exact tendsto_nhds_unique h ((w389876 x).congr fun _ => (w212221 x _).symm)

theorem w556583 (x : w560912 L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.v008408 = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, w212221, h]

theorem w687610 (x y : w560912 L) : (w663959 x y).map Prod.fst = x.v008408 :=
  (w556583 x (w704694 x y)).symm

theorem w362420 (x y : w560912 L) : (w663959 x y).map Prod.snd = y.v008408 :=
  (w556583 y (w189687 x y)).symm

theorem w650176 (x y : w560912 L) : (w663959 x y).real univ = v296260 L := by
  rw [← w501527 x, ← w687610 x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem w600026 (x : w560912 L) (a : ℝ) : x.v008408.real (Iio a) = v296260 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, w501527, w212221]

private theorem w859276 {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem w471503 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem w292617 (x : w560912 L) : MemLp (fun a : ℝ => a) 2 x.v008408 := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.v008408 := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine w471503 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (w859276 x.w143785 fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, w212221]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.v008408 := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine w471503 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (v296260 L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.w394606
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (w859276 hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, w600026]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem w317781 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (w663959 x y) :=
  (w687610 x y ▸ w292617 x).comp_of_map measurable_fst.aemeasurable

theorem w039952 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (w663959 x y) :=
  (w362420 x y ▸ w292617 y).comp_of_map measurable_snd.aemeasurable

end w560912

end w357961
