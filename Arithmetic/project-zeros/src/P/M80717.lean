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

private theorem w240421 (x : w560912 L) :
    (fun a => val (x.step a) - if a ≤ 0 then v296260 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then v296260 L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem w038903 (x : w560912 L) :
    Integrable fun a => val (x.step a) - if a < 0 then v296260 L else 0 := by
  have h := w164374 (⊤ : L) x
  simp only [top_inf_eq] at h
  exact h.congr (w240421 x)

theorem w740753 (x : w560912 L) :
    x.v463997 = ∫ a, (val (x.step a) - if a < 0 then v296260 L else 0) := by
  have h := w881173 (⊤ : L) x
  rw [w226703, w120078, one_mul] at h
  rw [h, ← integral_congr_ae (w240421 x)]
  simp only [top_inf_eq, v296260]

theorem w661957 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) : x.v463997 ≤ y.v463997 := by
  rw [w740753, w740753]
  exact integral_mono (w038903 x) (w038903 y) fun a =>
    sub_le_sub_right (w560912.w472769 (h a)) _

theorem w685910 (x y : w560912 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((w038903 x).norm.add (w038903 y).norm).mono'
    ((Antitone.measurable fun _ _ h => w560912.w472769 (x.anti h)).sub (Antitone.measurable
      fun _ _ h => w560912.w472769 (inf_le_inf (x.anti h) (y.anti h)))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (w858848 _ _)]
  split_ifs
  · rw [w759258]
    linarith [neg_abs_le (val (y.step a) - v296260 L), abs_nonneg (val (x.step a) - v296260 L),
      w560912.w021539 (x.step a ⊔ y.step a)]
  · unfold w919496.rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      w560912.w919790 (x.step a ⊓ y.step a)]

theorem w756970 (hm : v296260 L = 1) (x y : w560912 L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rw [← w848414]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (w663959 x y) :=
    ((w317781 x y).sub (w039952 x y)).integrable_sq
  have bound : ∀ t > 0, ∫ p, max (p.1 - p.2) 0 ∂w663959 x y ≤ (dist x y ^ 2 / t + t) / 2 := by
    intro t ht
    have hg : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2 / t + t) / 2) (w663959 x y) :=
      ((hf2.div_const t).add (integrable_const t)).div_const 2
    calc ∫ p, max (p.1 - p.2) 0 ∂w663959 x y ≤ ∫ p, ((p.1 - p.2) ^ 2 / t + t) / 2 ∂w663959 x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => le_max_right _ _) hg
            (Eventually.of_forall fun p => ?_)
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
          nlinarith [sq_nonneg (p.1 - p.2 - t)]
      _ = (dist x y ^ 2 / t + t) / 2 := by
          rw [integral_div, integral_add (hf2.div_const t) (integrable_const t), integral_div,
            integral_const, ← w375710, w650176, hm, one_smul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have : dist x y ^ 2 / (dist x y + ε) ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [bound (dist x y + ε) (by positivity)]

theorem w844834 (x : w560912 L) {a : ℝ} (ha : x.v008408 {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (w945007 x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.v008408) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, w600026, sub_sub_cancel]
    using (tendsto_const_nhds (x := v296260 L)).sub
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key)

theorem w221226 (y : w560912 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, lim⟩ :=
    w919496.down (fun n : ℕ => y.step n) (fun m n h => y.anti (Nat.cast_le.mpr h))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact w560912.w919790 _⟩
  have : b = ⊥ := by
    rw [eq_bot_iff, ← y.bot]
    exact le_iInf fun a => (hb ⌈a⌉₊).trans (y.anti (Nat.le_ceil a))
  rwa [this, w694147.val_bot] at lim

private theorem w258495 {M : Type*} [Lattice M] [w919496 M] {P Q : M} (h : P ≤ Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ i in l, val Q - val P ≤ u i) : P = Q :=
  w919496.w088851 h (by linarith [ge_of_tendsto hu hb])

theorem w022878 {L' : Type*} [w694147 L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → w560912 L) :
    w023178 fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have w387345 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun _ _ hab => w560912.w472769 (hs hab)
  have hlo : ∀ U, val (f U) ≤ ∑ i, val (U i) := fun U => by
    simpa only [bot, Pi.bot_apply, w694147.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi : ∀ U, v296260 L' - val (f U) ≤ ∑ i, (v296260 L - val (U i)) := fun U => by
    simpa only [top, Pi.top_apply, v296260] using short ⊤ U le_top
  refine ⟨hs, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine w258495 (le_iInf₂ fun b hb => hs (le_of_lt hb)) (l := 𝓝[<] a)
      (u := fun b => ∑ i, (val ((y i).step b) - val ((y i).step a))) ?_
      (eventually_nhdsWithin_of_forall fun b hb => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (w945007 (y i) a).sub_const (val ((y i).step a))
    · linarith [w560912.w472769 (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
        short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)]
  · refine w258495 le_top (l := atTop)
      (u := fun n : ℕ => ∑ i, (v296260 L - val ((y i).step (-n)))) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds (x := v296260 L)).sub (w389876 (y i))
    · have := hhi fun i => (y i).step (-n)
      unfold v296260 at *
      linarith [w560912.w472769 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · refine (w258495 bot_le (l := atTop)
      (u := fun n : ℕ => ∑ i, val ((y i).step n)) ?_ (Eventually.of_forall fun n => ?_)).symm
    · simpa using tendsto_finsetSum Finset.univ fun i _ => w221226 (y i)
    · rw [w694147.val_bot]
      linarith [w560912.w472769 (iInf_le (fun a => f fun i => (y i).step a) n),
        hlo fun i => (y i).step n]
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).w143785.norm)
      (measurable_id'.mul w387345).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (w560912.w919790 _)]
    exact mul_le_mul_of_nonneg_left ((hlo _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).w394606.norm)
      (measurable_id'.mul (measurable_const.sub w387345)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (w560912.w021539 _))]
    exact mul_le_mul_of_nonneg_left ((hhi _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)

end w560912
end w357961
