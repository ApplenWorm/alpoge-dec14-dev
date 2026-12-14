module

public import P.M95757

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w766070 {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (w236842 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' w236842.frequently

theorem w557059 (x y : w560912 L) :
    ∫⁻ a, ENNReal.ofReal (v560712 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(v296260 L) * w823143 x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (w543354 x y) (.of_forall fun a => w678893 _ _)]
  exact ENNReal.ofReal_le_ofReal (w575189 x y)

theorem w730261 {x y : ℕ → w560912 L} (h : Summable fun n => w823143 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => v560712 ((x n).step a) ((y n).step a) := by
  have w766448 : ∀ n, Measurable fun a => ENNReal.ofReal (v560712 ((x n).step a) ((y n).step a)) := fun n =>
    (w012724 _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (v560712 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (w766448 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => w557059 (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (w643000 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum w766448) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (w678893 _ _)] using ENNReal.summable_toReal ha.ne

theorem w166099 {x : ℕ → w560912 L} {y : w560912 L} (h : Tendsto (fun n => w823143 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => v560712 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => w823143 (x (k n)) y :=
    .of_nonneg_of_le (fun n => w643000 _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (w730261 (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem w052947 {s : ℕ → L} (h : Summable fun n => v560712 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0) := by
  let := w919496.v424952 (L := L)
  have w257306 : CauchySeq s := cauchySeq_of_summable_dist h
  exact w645728 s (Metric.cauchySeq_iff.1 w257306)

theorem w063321 {u : ℕ → w560912 L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => v560712 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => v560712 ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => v560712 ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    w313745 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have w302812 : Antitone fun a => val (y a) := fun a b h => w919496.w472769 (anti h)
    filter_upwards [h, w302812.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using w919496.w472769 (below a ha b hb)
    exact w088851 (above a ha) le ▸ hs a ha

theorem w434515 (x : w560912 L) : ∫⁻ t in Ioi (0:ℝ), x.v008408 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.v008408 (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (w292617 x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem w204363 (x : w560912 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (w434515 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← w212221, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem w836956 (x : w560912 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (v296260 L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (w434515 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← w600026, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem w466224 {s : ℕ → L} {b : L} (h : Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => w318761 _ _) h)

theorem w883885 {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem w348831 {u : ℕ → w560912 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => v560712 ((u n).step a) (y a)) atTop (𝓝 0)) (w236842 : ∀ n, ∫ s, s ^ 2 ∂(u n).v008408 ≤ B) :
    w023178 y := by
  have w766448 : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => w919496.w472769 (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun w894435 g₀ le => ⟨(measurable_id'.mul w894435).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (w766448 anti) (fun _ => w694147.w919790 _) <| w766070
      (fun n => measurable_id'.mul (w766448 (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (w466224 ht).const_mul t))
      (.of_forall fun n => (w204363 (u n)).trans (ENNReal.ofReal_le_ofReal (w236842 n)))
  have neg : IntegrableOn (fun t => t * (v296260 L - val (y (-t)))) (Ioi 0) :=
    finite (((w766448 anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (w694147.w021539 _)) <|
      w766070 (fun n => measurable_id'.mul (((w766448 (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((w466224 ht).const_sub _).const_mul t))
        (.of_forall fun n => (w836956 (u n)).trans (ENNReal.ofReal_le_ofReal (w236842 n)))
  refine ⟨anti, left, w694147.w614521 (sub_nonpos.1 (le_of_eq ?_)), w694147.w974805 (le_of_eq ?_), pos, ?_⟩
  · exact w883885 neg (sub_nonneg.2 (w694147.w021539 _))
      fun t => sub_le_sub_left (w919496.w472769 (le_iSup y _)) _
  · exact w883885 pos (w694147.w919790 _) fun t => w919496.w472769 (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem w209279 (x y : w560912 L) : ∫ s, s ^ 2 ∂x.v008408 ≤ 2 * w823143 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.v008408 := by
  have i₁ := (w353645 x y).integrable_sq.const_mul 2
  have i₂ := (w039952 x y).integrable_sq.const_mul 2
  rw [← w687610 x y, ← w362420 x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), w616879, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (w317781 x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem w721033 (x y v : w560912 L) (r : ℝ) :
    w282760 x y r + w282760 y x r ≤ w282760 x v r + w282760 v x r + ∫ a, v560712 (v.step a) (y.step a) := by
  have h₁ := w102505 x v y r 0
  have h₂ := w102505 y v x 0 r
  have h₃ := integral_add (w170618 v y 0) (w170618 y v 0)
  simp only [add_zero, zero_add, sub_zero, ← w189959, w282760] at *
  linarith

theorem w977966 (x y : w560912 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (w282760 x y r + w282760 y x r) = ENNReal.ofReal (w823143 x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => w282760 x y r + w282760 y x r) (Ioi 0) := (w119537 x y).add (w119537 y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (w916921 _ _ _) (w916921 _ _ _)),
    w398145, integral_add (w119537 x y) (w119537 y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem w079797 {x y : w560912 L} {v : ℕ → w560912 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, v560712 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (w236842 : ∀ᶠ n in atTop, w823143 x (v n) ≤ C) : w823143 x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => w282760 x (v n) r + w282760 (v n) x r) atTop (𝓝 (w282760 x y r + w282760 y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := w721033 x y (v n) r
    have h₂ := w721033 x (v n) y r
    simp only [w640794 (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have w352156 := w766070 (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (w581343 x (v n)).measurable.fun_add (w581343 (v n) x).measurable) (.of_forall conv)
    (w236842.mono fun n hn => by
      rw [w977966]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact w643000 _ _))
  rw [w977966, ENNReal.ofReal_le_ofReal_iff (by positivity)] at w352156
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem w953035 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => v560712 p (s n)) atTop (𝓝 (v560712 p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := w654087 p (s n) b
  have h₂ := w654087 p b (s n)
  rw [w640794 b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem w613138 (u : ℕ → w560912 L) (h : ∀ N n m, N ≤ n → N ≤ m → w823143 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => w823143 (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => w823143 (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => w643000 _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := w063321 ((w730261 sum).mono fun a => w052947)
  have w236842 : ∀ n, ∫ s, s ^ 2 ∂(u n).v008408 ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).v008408 := fun n => by
    refine (w209279 (u n) (u 0)).trans ?_
    gcongr
    exacts [w643000 _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : w560912 L := .v376620 s (w348831 anti left lim w236842)
  have w305471 : ∀ n, ∀ᶠ m in atTop, w823143 (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have w281695 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, v560712 ((u n).step a) (y.step a) ≤ √(v296260 L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (w543354 _ y) (.of_forall fun a => w678893 _ _)]
    refine w766070 (fun m => w012724 (u n) (u m)) (lim.mono fun a => w953035 _)
      ((w305471 n).mono fun m hm => (w557059 _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, v560712 ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => w678893 _ _) one (by simpa using w281695.const_mul √(v296260 L))
  exact ⟨y, squeeze_zero (fun n => w643000 _ _) (fun n => w079797 (by positivity) l1 (w305471 n)) w281695⟩

end w357961.w371586
