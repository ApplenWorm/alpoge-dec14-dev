module

public import P.M49636

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
variable {L : Type*} [w694147 L]

theorem w472769 {a b : L} (h : a ≤ b) : val a ≤ val b := w919496.strict.monotone h
theorem w919790 (a : L) : 0 ≤ val a := w694147.val_bot (L := L) ▸ w472769 bot_le
theorem w021539 (a : L) : val a ≤ v296260 L := w472769 le_top

instance (x y : w560912 L) : IsFiniteMeasure (w663959 x y) := (w254733 x y).choose_spec.1
instance (x : w560912 L) : IsFiniteMeasure x.v008408 := by unfold v008408; infer_instance
theorem w076839 (x y : w560912 L) (a b : ℝ) : (w663959 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (w254733 x y).choose_spec.2 a b

theorem w389876 (y : w560912 L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (v296260 L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := w919496.up _ mono ⟨v296260 L, by rintro _ ⟨n, rfl⟩; exact w021539 _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem w128269 (S : L) (y : w560912 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - v296260 L) atTop (𝓝 (val S)) := by
    simpa using ((w389876 y).const_add (val S)).sub_const (v296260 L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => w472769 inf_le_left
  have := w919496.w391512 S (y.step (-n))
  have := w021539 (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem w547726 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem w562734 (x y : w560912 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : w663959 x y = μ :=
  w547726 fun a b => by rw [w076839, h]

theorem w240448 (x y : w560912 L) : w663959 y x = (w663959 x y).map Prod.swap :=
  w562734 _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      w076839, inf_comm]

private theorem w958808 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem w491333 : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem w547461 : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem w229428 (x y : w560912 L) (a : ℝ) : (w663959 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := w958808 (w663959 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (w547461 h)
  rw [← prod_iUnion, w491333] at lim
  simp only [w076839] at lim
  exact tendsto_nhds_unique lim (w128269 _ y)

theorem w509481 (x y : w560912 L) (b : ℝ) : (w663959 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [w240448 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, w229428]

private theorem w704694 (x y : w560912 L) (a : ℝ) : ((w663959 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, w229428]

theorem w212221 (x : w560912 L) (a : ℝ) : x.v008408.real (Ici a) = val (x.step a) := w704694 x x a

theorem w501527 (x : w560912 L) : x.v008408.real univ = v296260 L := by
  have lim := w958808 x.v008408 w547461
  rw [w491333] at lim
  simp only [w212221] at lim
  exact tendsto_nhds_unique lim (w389876 x)

theorem w556583 (x : w560912 L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.v008408 = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [w212221, h])

theorem w687610 (x y : w560912 L) : (w663959 x y).map Prod.fst = x.v008408 := (w556583 x (w704694 x y)).symm

theorem w362420 (x y : w560912 L) : (w663959 x y).map Prod.snd = y.v008408 := by
  rw [w240448 y x, Measure.map_map measurable_snd measurable_swap]
  exact w687610 y x

theorem w650176 (x y : w560912 L) : (w663959 x y).real univ = v296260 L := by
  rw [← w501527 x, ← w687610 x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem w600026 (x : w560912 L) (a : ℝ) : x.v008408.real (Iio a) = v296260 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, w501527, w212221]

private theorem w859276 {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem w471503 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem w292617 (x : w560912 L) : MemLp (fun a : ℝ => a) 2 x.v008408 := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.v008408 := by
    refine w471503 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (w859276 x.w143785 fun t ht => ?_)
    rw [← w212221]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.v008408 := by
    refine w471503 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (v296260 L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.w394606
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (w859276 int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← w600026, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem w317781 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (w663959 x y) := by
  have := w292617 x
  rw [← w687610 x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem w039952 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (w663959 x y) := by
  have := w292617 y
  rw [← w362420 x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end w560912

end w357961
