module

public import P.M95757

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w766070 {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (w236842 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' w236842.frequently

theorem w557059 (x y : w560912 L) :
    ∫⁻ a, ENNReal.ofReal (v560712 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(v296260 L) * w823143 x y) :=
  (ofReal_integral_eq_lintegral_ofReal (w543354 x y)
    (ae_of_all _ fun _ => w678893 _ _)).ge.trans (ENNReal.ofReal_le_ofReal (w575189 x y))

theorem w730261 {x y : ℕ → w560912 L} (h : Summable fun n => w823143 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => v560712 ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (v560712 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (w012724 _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => w557059 _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (w643000 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (w012724 (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (w678893 _ _)] using ENNReal.summable_toReal ha.ne

theorem w166099 {x : ℕ → w560912 L} {y : w560912 L}
    (h : Tendsto (fun n => w823143 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => v560712 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => w823143 (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (w730261 (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => w643000 _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem w052947 {s : ℕ → L} (h : Summable fun n => v560712 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := w919496.v424952
  have _ := w919496.v452909 (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem w063321 {u : ℕ → w560912 L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => v560712 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => v560712 ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => v560712 ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => v560712 ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have w002666 : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    w313745 (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have w459039 : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => w002666 a ha c hc.1 hc.2.le
  have w367924 : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => w919496.w472769 (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => w919496.w472769 (w367924 a ha a' h'))
    rw [← w919496.w088851 (w459039 a ha) hle]
    exact hw a ha

theorem w434515 (x : w560912 L) : ∫⁻ t in Ioi (0:ℝ), x.v008408 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.v008408) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (w292617 x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem w204363 (x : w560912 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (w434515 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← w212221, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem w836956 (x : w560912 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (v296260 L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.v008408) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (w434515 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← w600026, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem w466224 {s : ℕ → L} {b : L} (h : Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact w318761 _ _) h

theorem w883885 {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra w713276
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact w713276 (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem w895718 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (w586492 : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (w236842 : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ w586492))).2 ((w766070 hf lim (.of_forall w236842)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem w348831 {u : ℕ → w560912 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => v560712 ((u n).step a) (y a)) atTop (𝓝 0))
    (w236842 : ∀ n, ∫ s, s ^ 2 ∂(u n).v008408 ≤ B) :
    w023178 y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => w919496.w472769 (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    w895718 (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (w560912.w919790 _))
      (ae_restrict_of_ae (lim.mono fun t ht => (w466224 ht).const_mul t))
      fun n => (w204363 (u n)).trans (ENNReal.ofReal_le_ofReal (w236842 n))
  have w626197 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (v296260 L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have w466808 : IntegrableOn (fun t => t * (v296260 L - val (y (-t)))) (Ioi 0) :=
    w895718 (f := fun n t => t * (v296260 L - val ((u n).step (-t))))
      (fun n => w626197 _ (u n).anti) (w626197 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (w560912.w021539 _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((w466224 ht).const_sub _).const_mul t))
      fun n => (w836956 (u n)).trans (ENNReal.ofReal_le_ofReal (w236842 n))
  have bot : ⨅ a, y a = ⊥ := w694147.w974805 (le_of_eq
    (w883885 (g := fun t => val (y t)) hPos (w560912.w919790 _)
      fun t => w919496.w472769 (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := w694147.w614521 (by
    linarith [w883885 (g := fun t => v296260 L - val (y (-t))) w466808
      (sub_nonneg.2 (w560912.w021539 (⨆ a, y a)))
      fun t => sub_le_sub_left (w919496.w472769 (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using w466808.neg

theorem w209279 (x y : w560912 L) :
    ∫ s, s ^ 2 ∂x.v008408 ≤ 2 * w823143 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.v008408 := by
  have h1 := ((w353645 x y).integrable_sq).const_mul 2
  have h2 := ((w039952 x y).integrable_sq).const_mul 2
  rw [← w687610 x y, ← w362420 x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), w616879, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (w317781 x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem w721033 (x y v : w560912 L) (r : ℝ) :
    w282760 x y r + w282760 y x r ≤ w282760 x v r + w282760 v x r + ∫ a, v560712 (v.step a) (y.step a) := by
  have h1 := w102505 x v y r 0
  have h2 := w102505 y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : w282760 v y 0 + w282760 y v 0 = ∫ a, v560712 (v.step a) (y.step a) := by
    simpa [w560912.w282760, w189959] using (integral_add (w170618 v y 0) (w170618 y v 0)).symm
  linarith

theorem w977966 (x y : w560912 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (w282760 x y r + w282760 y x r) =
      ENNReal.ofReal (w823143 x y ^ 2 / 2) := by
  rw [w398145, ← integral_add (w119537 x y) (w119537 y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => w282760 x y r + w282760 y x r)
      ((w119537 x y).add (w119537 y x))
      (ae_of_all _ fun r => add_nonneg (w916921 _ _ _) (w916921 _ _ _))]

theorem w079797 {x y : w560912 L} {v : ℕ → w560912 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, v560712 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (w236842 : ∀ᶠ n in atTop, w823143 x (v n) ≤ C) : w823143 x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, v560712 ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => w678893 _ _
  have hm : ∀ a b : w560912 L, Measurable (w282760 a b) := fun a b => (w581343 a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (w282760 x y r + w282760 y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine w766070
      (f := fun n r => min (w282760 x y r + w282760 y x r) (w282760 x (v n) r + w282760 (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (w236842.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (w282760 x y r + w282760 y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [w721033 x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [w977966]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [w643000 x (v n)])
  rw [w977966, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [w643000 x y]

theorem w953035 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => v560712 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => v560712 p (s n)) atTop (𝓝 (v560712 p b)) := by
  let _ : MetricSpace L := w919496.v424952
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem w613138 (u : ℕ → w560912 L)
    (h : ∀ N n m, N ≤ n → N ≤ m → w823143 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => w823143 (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := w063321 (u := u)
    ((w730261 (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => w643000 _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      w052947 (s := fun n => (u n).step a) ha)
  have hy : w023178 y := w348831 (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).v008408) anti left lim
    fun n => by
      nlinarith [w209279 (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, w643000 (u n) (u 0)]
  have w281695 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, v560712 ((u m).step a) ((w560912.v376620 y hy).step a) ≤ √(v296260 L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (w543354 (u m) (w560912.v376620 y hy)) (ae_of_all _ fun a => w678893 _ _)]
    exact w766070 (fun j => w012724 (u m) (u j))
      (lim.mono fun a ha => w953035 _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (w557059 _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have w308160 : Tendsto (fun m => ∫ a, v560712 ((u m).step a) ((w560912.v376620 y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => w678893 _ _) hl
      (by simpa using w281695.const_mul (√(v296260 L)))
  exact ⟨w560912.v376620 y hy, squeeze_zero (fun n => w643000 _ _) (fun n => w079797
    (v := u) (by positivity) w308160 ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    w281695⟩

end w357961.w371586
