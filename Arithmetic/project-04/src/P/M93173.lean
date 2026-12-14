import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w299443

def v024928 (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

lemma w594923 (δ : ℝ) : MeasurableSet (v024928 δ) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma w207274 (δ : ℝ) : volume (v024928 δ) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma w081282 {δ : ℝ} {s : ℂ} : s ∈ v024928 δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [v024928, and_comm]

lemma w418146 {δ M : ℝ} {v : ℂ → ℝ} (h : ∀ s ∈ v024928 δ, v s ≤ M) :
    ∫⁻ s in v024928 δ, ENNReal.ofReal (v s) < ⊤ := by
  calc ∫⁻ s in v024928 δ, ENNReal.ofReal (v s) ≤ ∫⁻ _ in v024928 δ, ENNReal.ofReal M :=
        setLIntegral_mono' (w594923 δ) fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
    _ = ENNReal.ofReal M * volume (v024928 δ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (w207274 δ)

lemma w219752 {δ K : ℝ} {u v : ℂ → ℝ} (hK : 0 ≤ K) (h : ∀ s ∈ v024928 δ, u s ≤ K * v s)
    (w573381 : ∫⁻ s in v024928 δ, ENNReal.ofReal (v s) < ⊤) : ∫⁻ s in v024928 δ, ENNReal.ofReal (u s) < ⊤ := by
  have : ∫⁻ s in v024928 δ, ENNReal.ofReal (u s) ≤
      ENNReal.ofReal K * ∫⁻ s in v024928 δ, ENNReal.ofReal (v s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (w594923 δ) fun s hs => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w573381)

lemma w294381 {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ s in v024928 δ, ENNReal.ofReal (‖s‖ ^ y) < ⊤ ↔ -2 < y := by
  set f : ℝ → ℝ := (Ioo 0 δ).indicator fun t => t ^ y with w388461
  have hmem : ∀ s : ℂ, ‖s‖ ∈ Ioo 0 δ ↔ s ∈ v024928 δ := by
    intro s; rw [w081282, mem_Ioo, norm_pos_iff]
  have hf : ∀ s : ℂ, ENNReal.ofReal (f ‖s‖) =
      (v024928 δ).indicator (fun s : ℂ => ENNReal.ofReal (‖s‖ ^ y)) s := by
    intro s
    by_cases hs : s ∈ v024928 δ
    · rw [indicator_of_mem hs, w388461, indicator_of_mem ((hmem s).2 hs)]
    · rw [indicator_of_notMem hs, w388461, indicator_of_notMem (mt (hmem s).1 hs),
        ENNReal.ofReal_zero]
  have hfm : Measurable f := (measurable_id.pow_const y).indicator measurableSet_Ioo
  have w029106 : ∀ t, 0 ≤ f t := fun t => by
    rw [w388461]; exact indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) t
  have h1 : ∫⁻ s in v024928 δ, ENNReal.ofReal (‖s‖ ^ y) = ∫⁻ s : ℂ, ENNReal.ofReal (f ‖s‖) := by
    rw [← lintegral_indicator (w594923 δ)]
    exact lintegral_congr fun s => (hf s).symm
  rw [h1, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℂ => f ‖s‖) (hfm.comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun s => w029106 _),
    integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h2 : (fun t : ℝ => t ^ (2 - 1) • f t) = (Ioo 0 δ).indicator fun t => t ^ (y + 1) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · rw [indicator_of_mem ht, w388461, indicator_of_mem ht, smul_eq_mul,
        Real.rpow_add_one ht.1.ne']
      norm_num; ring
    · rw [indicator_of_notMem ht, w388461, indicator_of_notMem ht, smul_zero]
  rw [h2, integrableOn_iff_integrable_of_support_subset, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  · constructor <;> intro h <;> linarith
  · intro t ht
    by_contra h'
    exact ht (indicator_of_notMem (fun h'' => h' h''.1) _)

lemma w207770 {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ1 : δ ≤ 1) (hδr : δ ≤ r / 2) :
    v024928 δ ⊆ w940834 e (r / 2) := by
  intro s hs
  rw [w081282] at hs
  refine ⟨hs.1, ?_⟩
  calc ‖s‖ ^ e ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (hs.2.le.trans hδ1) he.ne'
    _ < δ := hs.2
    _ ≤ r / 2 := hδr

lemma w514376 {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ r / 2) {v : ℂ → ℝ} (w573381 : ContinuousOn v (w940834 e r)) :
    ∫⁻ s in w940834 e (r / 2), ENNReal.ofReal (v s) < ⊤ ↔
      ∫⁻ s in v024928 δ, ENNReal.ofReal (v s) < ⊤ := by
  have hsub := w207770 he hδ1 hδr
  set K : Set ℂ := {s | δ ≤ ‖s‖ ∧ ‖s‖ ^ e ≤ r / 2} with w423438
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_norm.pow e) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 1 (r / 2), fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases h : ‖s‖ ≤ 1
      · exact h.trans (le_max_left _ _)
      · push Not at h
        exact (le_self_pow₀ h.le he.ne').trans (hs.2.trans (le_max_right _ _))
  have w416683 : K ⊆ w940834 e r := fun s hs =>
    ⟨norm_pos_iff.1 (hδ.trans_le hs.1), hs.2.trans_lt (by linarith)⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (w573381.mono w416683)
  have hK : ∫⁻ s in K, ENNReal.ofReal (v s) < ⊤ := by
    calc ∫⁻ s in K, ENNReal.ofReal (v s) ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
          setLIntegral_mono' hKc.measurableSet fun s hs => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  constructor
  · intro h; exact (lintegral_mono_set hsub).trans_lt h
  · intro h
    have hcov : w940834 e (r / 2) ⊆ v024928 δ ∪ K := by
      intro s hs
      by_cases h1 : ‖s‖ < δ
      · exact Or.inl (w081282.2 ⟨hs.1, h1⟩)
      · exact Or.inr ⟨not_lt.1 h1, hs.2.le⟩
    calc ∫⁻ s in w940834 e (r / 2), ENNReal.ofReal (v s)
        ≤ ∫⁻ s in v024928 δ ∪ K, ENNReal.ofReal (v s) := lintegral_mono_set hcov
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h, hK⟩

lemma w428927 (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (w946858 β e) s‖ = e * ‖s‖ ^ w746342 β e := by
  cases β with
  | none =>
    have h : w946858 none e = fun s : ℂ => s ^ (-(e : ℤ)) := by
      funext s; simp [w946858, zpow_neg, zpow_natCast]
    rw [h, deriv_zpow, norm_mul, norm_zpow]
    simp [w746342]
    left; ring_nf
  | some b =>
    have h : w946858 (some b) e = fun s : ℂ => b + s ^ ((e : ℤ)) := by
      funext s; simp [w946858, zpow_natCast]
    rw [h, deriv_const_add, deriv_zpow, norm_mul, norm_zpow]
    simp [w746342]


def w478512 (δ : ℝ) (w : ℂ → ℝ) (y : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ∈ v024928 δ, c * ‖s‖ ^ y ≤ w s ∧ w s ≤ C * ‖s‖ ^ y

lemma w478512.mono {δ δ' y : ℝ} {w : ℂ → ℝ} (h : w478512 δ w y) (hδ : δ' ≤ δ) : w478512 δ' w y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => h s (by rw [w081282] at hs ⊢; exact ⟨hs.1, hs.2.trans_le hδ⟩)⟩

lemma w478512.congr {δ y : ℝ} {w w' : ℂ → ℝ} (h : w478512 δ w y) (hw : ∀ s ∈ v024928 δ, w s = w' s) :
    w478512 δ w' y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => hw s hs ▸ h s hs⟩

lemma w478512.v712382 {δ y y' : ℝ} {w : ℂ → ℝ} (h : w478512 δ w y) (hy : y = y') : w478512 δ w y' := hy ▸ h

lemma w478512.mul {δ y y' : ℝ} {w w' : ℂ → ℝ} (h : w478512 δ w y) (h' : w478512 δ w' y') :
    w478512 δ (fun s => w s * w' s) (y + y') := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_nonneg hC hC', fun s hs => ?_⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (w081282.1 hs).1
  have w978985 := Real.rpow_pos_of_pos hs0 y
  have w781284 := Real.rpow_pos_of_pos hs0 y'
  have a1 := h s hs
  have a2 := h' s hs
  have w579066 : 0 ≤ w s := (by positivity : (0 : ℝ) ≤ c * ‖s‖ ^ y).trans a1.1
  have w565384 : 0 ≤ w' s := (by positivity : (0 : ℝ) ≤ c' * ‖s‖ ^ y').trans a2.1
  rw [Real.rpow_add hs0]
  constructor
  · calc c * c' * (‖s‖ ^ y * ‖s‖ ^ y') = (c * ‖s‖ ^ y) * (c' * ‖s‖ ^ y') := by ring
      _ ≤ w s * w' s := mul_le_mul a1.1 a2.1 (by positivity) w579066
  · calc w s * w' s ≤ (C * ‖s‖ ^ y) * (C' * ‖s‖ ^ y') := mul_le_mul a1.2 a2.2 w565384 (by positivity)
      _ = C * C' * (‖s‖ ^ y * ‖s‖ ^ y') := by ring

lemma w535756 {δ y : ℝ} (hδ : 0 < δ) {w : ℂ → ℝ} (h : w478512 δ w y) :
    ∫⁻ s in v024928 δ, ENNReal.ofReal (w s) < ⊤ ↔ -2 < y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  rw [← w294381 hδ y]
  constructor
  · intro hw
    refine w219752 (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    exact (h s hs).1
  · intro hp
    exact w219752 hC (fun s hs => (h s hs).2) hp

lemma w140999 {δ y : ℝ} {w : ℂ → ℝ} (F : ℂ → ℂ) (h : w478512 δ w y) :
    ∫⁻ s in v024928 δ, ENNReal.ofReal (‖F s‖ ^ 2 * w s) < ⊤ ↔
      ∫⁻ s in v024928 δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ y) < ⊤ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  constructor
  · intro hw
    refine w219752 (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    calc c * (‖F s‖ ^ 2 * ‖s‖ ^ y) = ‖F s‖ ^ 2 * (c * ‖s‖ ^ y) := by ring
      _ ≤ ‖F s‖ ^ 2 * w s := mul_le_mul_of_nonneg_left (h s hs).1 (by positivity)
  · intro hp
    refine w219752 hC (fun s hs => ?_) hp
    calc ‖F s‖ ^ 2 * w s ≤ ‖F s‖ ^ 2 * (C * ‖s‖ ^ y) :=
          mul_le_mul_of_nonneg_left (h s hs).2 (by positivity)
      _ = C * (‖F s‖ ^ 2 * ‖s‖ ^ y) := by ring

lemma w856910 (l : v602443) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (v024928 δ))
    (hL : ∫⁻ s in v024928 δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ v024928 δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : v506607 1, ξ ∈ ball (0 : v506607 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have w183856 : ∀ ξ : v506607 1, ξ ∈ {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ v024928 δ := by
    intro ξ
    rw [w081282, mem_ofPred_eq, hball, and_comm]
  have w424751 : Differentiable ℂ (fun ξ : v506607 1 => ξ 0) := differentiable_apply 0
  have w005232 : ball (0 : v506607 1) δ ⊆ closure {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : v506607 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : v506607 1 => G (ξ 0))
      {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0} :=
    hG.comp w424751.differentiableOn (fun ξ hξ => (w183856 ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : v506607 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (v024928 δ)
    have w181343 : {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' v024928 δ := by
      ext ξ
      exact w183856 ξ
    rw [w181343]
    exact key.trans_lt hL
  obtain ⟨g, hg, w566702⟩ := l.w338512 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    w424751.differentiableOn w005232 hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, w311964⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [w081282] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : v506607 1) δ | ξ 0 ≠ 0} := by
    rw [w183856, w081282]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := w566702 hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := w311964 hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

lemma w153495 (l : v602443) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (v024928 δ))
    (hL : ∫⁻ s in v024928 δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    w038964 F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (v024928 δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (w081282.1 h).1 rfl))
  have w932139 : ∫⁻ s in v024928 δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', w472162, hM⟩ := w856910 l hδ hG w932139
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', w472162, fun s hs hs0 => ?_⟩)⟩
  have w936455 : s ≠ 0 := hs0
  have w932553 : s ∈ v024928 δ' := w081282.2 ⟨w936455, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s w932553
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N w936455, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma w885897 {F : ℂ → ℂ} {N : ℤ} (h : w038964 F N) :
    ∃ K δ' : ℝ, 0 < δ' ∧ ∀ s ∈ v024928 δ', ‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ', w472162, w943137⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c ^ 2, δ', w472162, fun s hs => ?_⟩
  rw [w081282] at hs
  have h1 : ‖F s‖ ≤ c * ‖s‖ ^ N := w943137 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have h2 : ‖F s‖ ^ 2 ≤ (c * ‖s‖ ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) = c ^ 2 := by
    rw [mul_pow, ← zpow_natCast (‖s‖ ^ N), ← zpow_mul, mul_assoc, ← zpow_add₀ hs0,
      show N * ((2 : ℕ) : ℤ) + -2 * N = 0 by push_cast; ring, zpow_zero, mul_one]
  rw [Real.rpow_intCast]
  calc ‖F s‖ ^ 2 * ‖s‖ ^ (-2 * N) ≤ (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = c ^ 2 := h3


lemma w967594 (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (w946858 β e) s‖ ^ 2 = (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (w746342 β e : ℝ)) := by
  rw [w428927, mul_pow, ← Real.rpow_intCast,
    ← Real.rpow_natCast (‖s‖ ^ ((w746342 β e : ℤ) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

lemma w364538 (β : Option ℂ) {e : ℕ} (he : 0 < e) (δ : ℝ) :
    w478512 δ (fun s => ‖deriv (w946858 β e) s‖ ^ 2) (2 * (w746342 β e : ℝ)) :=
  ⟨(e : ℝ) ^ 2, (e : ℝ) ^ 2, pow_pos (Nat.cast_pos.2 he) 2, by positivity, fun s _ => by
    dsimp only; rw [w967594]; exact ⟨le_rfl, le_rfl⟩⟩

lemma w175342 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : w253765 σ φ a) :
    ∃ δ > 0, w478512 δ (fun s => Real.exp (φ (σ s))) (2 * a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ, w943137⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨δ, hδ, Real.exp (-c), Real.exp c, Real.exp_pos _, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [w081282] at hs
  have h1 := w943137 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hx : Real.exp (a * Real.log (‖s‖ ^ 2)) = ‖s‖ ^ (2 * a) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs.1), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← hx, ← Real.exp_add, ← Real.exp_add]
  rw [abs_le] at h1
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [h1.1, h1.2]

lemma w947209 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : w253765 σ φ a) :
    w253765 σ (fun x => -φ x) (-a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun s hs => ?_⟩
  rw [← abs_neg]
  convert hs using 2
  ring

lemma w801988 (β : Option ℂ) (e : ℕ) (m : ℕ) :
    w478512 1 (fun s => ((1 + ‖w946858 β e s‖ ^ 2) ^ m)⁻¹)
      (2 * (((β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ)) : ℝ)) := by
  cases β with
  | none =>
    refine ⟨(2 ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [w081282] at hs
    have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs.1
    set Y := ‖w946858 none e s‖ ^ 2 with hY
    have w356727 : Y = ((‖s‖ ^ e)⁻¹) ^ 2 := by
      rw [hY]; simp [w946858, norm_inv, norm_pow]
    have w722820 : 1 ≤ Y := by
      rw [w356727]
      have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.2.le
      have h2 : 1 ≤ (‖s‖ ^ e)⁻¹ := one_le_inv₀ (by positivity) |>.2 this
      nlinarith
    have w462571 : ‖s‖ ^ (2 * (((none : Option ℂ).elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ) : ℝ)) =
        (Y ^ m)⁻¹ := by
      rw [w356727]
      simp only [Option.elim]
      rw [show (2 : ℝ) * (((m : ℤ) * (e : ℤ) : ℤ) : ℝ) = ((2 * m * e : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, ← pow_mul, inv_pow, inv_inv, ← pow_mul]
      ring_nf
    rw [w462571]
    have w439650 : 0 < Y := by linarith
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    · rw [one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ w439650.le (by linarith) m)
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [w081282] at hs
    simp only [Option.elim, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hb : ‖w946858 (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [w946858, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs.2.le (n := e)]
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (w946858 (some b) e s)]) m)
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [norm_nonneg (w946858 (some b) e s)]))


lemma w042616 (β : Option ℂ) (e : ℕ) (r : ℝ) :
    ContinuousOn (fun s => ‖deriv (w946858 β e) s‖ ^ 2) (w940834 e r) := by
  refine ContinuousOn.congr (f := fun s => (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (w746342 β e : ℝ))) ?_
    fun s _ => w967594 β e s
  exact continuousOn_const.mul
    (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1))

lemma w363245 {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) (β : Option ℂ)
    {σ : ℂ → X} {φ : X → ℝ} (w483415 : ContinuousOn (fun s => φ (σ s)) (w940834 e r)) {a : ℝ}
    (ha : w253765 σ φ a) :
    ∫⁻ s in w940834 e (r / 2), ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (w946858 β e) s‖ₑ ^ 2 < ⊤ ↔ -1 < a + w746342 β e := by
  set W : ℂ → ℝ := fun s => Real.exp (φ (σ s)) * ‖deriv (w946858 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (w946858 β e) s‖ₑ ^ 2 = ENNReal.ofReal (W s) := by
    intro s
    rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have w292249 : ContinuousOn W (w940834 e r) :=
    (Real.continuous_exp.comp_continuousOn w483415).mul (w042616 β e r)
  obtain ⟨δ0, w522544, hc0⟩ := w175342 ha
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min w522544 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have w673740 : w478512 (min (min δ0 1) (r / 2)) W (2 * a + 2 * (w746342 β e : ℝ)) :=
    (hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul (w364538 β he _)
  exact (w514376 he hδ hδ1 hδr w292249).trans ((w535756 hδ w673740).trans
    ⟨fun h => by linarith, fun h => by linarith⟩)

lemma w303389 (l : v602443) {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r)
    (β : Option ℂ) {σ : ℂ → X} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (w940834 e r))
    {ψ : X → ℝ} (w062132 : ContinuousOn (fun s => ψ (σ s)) (w940834 e r)) {φ : X → ℝ} (m : ℕ)
    (hψ : ∀ s ∈ w940834 e r, ψ (σ s) = φ (σ s) + m * Real.log (1 + ‖w946858 β e s‖ ^ 2))
    {a : ℤ} (ha : w253765 σ φ a) :
    ∫⁻ s in w940834 e (r / 2), ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (w946858 β e) s‖ₑ ^ 2 < ⊤ ↔
      w038964 F (a - w746342 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0) := by
  set N : ℤ := a - w746342 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 with hN
  set W : ℂ → ℝ := fun s => Real.exp (-ψ (σ s)) * ‖deriv (w946858 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (w946858 β e) s‖ₑ ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2 * W s) := by
    intro s
    rw [hW, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have w292249 : ContinuousOn (fun s => ‖F s‖ ^ 2 * W s) (w940834 e r) :=
    (hF.continuousOn.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn w062132.neg).mul (w042616 β e r))
  obtain ⟨δ0, w522544, hc0⟩ := w175342 (w947209 ha)
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min w522544 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → δ ≤ r / 2 → v024928 δ ⊆ w940834 e r := fun h1 h2 s hs => by
    have := w207770 he h1 h2 hs
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have w673740 : w478512 (min (min δ0 1) (r / 2)) W ((-2 * N : ℤ) : ℝ) := by
    have h3 := ((hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul
      ((w801988 β e m).mono hδ1)).mul (w364538 β he (min (min δ0 1) (r / 2)))
    refine (h3.congr fun s hs => ?_).v712382 ?_
    · show Real.exp (-φ (σ s)) * ((1 + ‖w946858 β e s‖ ^ 2) ^ m)⁻¹ *
          ‖deriv (w946858 β e) s‖ ^ 2 = Real.exp (-ψ (σ s)) * ‖deriv (w946858 β e) s‖ ^ 2
      rw [hψ s (hsub hδ1 hδr hs), neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _),
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    · rw [hN]
      push_cast
      ring
  constructor
  · intro h
    exact w153495 l hδ N (hF.mono (hsub hδ1 hδr))
      ((w140999 F w673740).1 ((w514376 he hδ hδ1 hδr w292249).1 h))
  · intro h
    obtain ⟨K, δ', w472162, hK⟩ := w885897 h
    have hm : 0 < min (min (min δ0 1) (r / 2)) δ' := lt_min hδ w472162
    have hm1 : min (min (min δ0 1) (r / 2)) δ' ≤ 1 := (min_le_left _ _).trans hδ1
    have w670618 : min (min (min δ0 1) (r / 2)) δ' ≤ r / 2 := (min_le_left _ _).trans hδr
    refine (w514376 he hm hm1 w670618 w292249).2 ((w140999 F (w673740.mono (min_le_left _ _))).2
      (w418146 fun s hs => hK s ?_))
    rw [w081282] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

end w299443

theorem w299443 : w341683 := by
  intro l X _ C k β e σ r φ hC hE hφ
  obtain ⟨w938110, -, -, -, -, -, w749115⟩ := l.w446309 X C k β e σ r hC hE
  obtain ⟨hpc, -, -, -, -, hcont, -, -⟩ := l.w793227 1 X C hC
  obtain ⟨hr, -, w234761, -⟩ := hE
  have w617200 : ∀ i, ContinuousOn (σ i) (w940834 (e i) r) := fun i => (w234761 i).2.2.1
  have w344819 : ∀ i, MapsTo (σ i) (w940834 (e i) r) C.Ω := fun i s hs => ((w234761 i).2.2.2 s hs).1
  have hα : ContinuousOn C.α C.Ω := by
    have hn : Continuous fun v : v506607 1 => w142498 v :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
    refine ContinuousOn.log (continuousOn_const.add (hn.comp_continuousOn hpc)) fun x _ => ?_
    have : 0 ≤ w142498 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨fun a ha => ?_, fun a m ha => ?_⟩
  · have hg : ContinuousOn (fun x => Real.toNNReal (Real.exp (φ x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    refine (w749115 _ hg).trans (forall_congr' fun i => ?_)
    exact w299443.w363245 (w234761 i).1 hr (β i) (hφ.comp (w617200 i) (w344819 i)) (ha i)
  · ext f
    simp only [w166840.v179057, w166840.v124024, w807118, mem_ofPred_eq]
    refine and_congr_right fun hf => and_congr_right fun _ => ?_
    have hfc : ContinuousOn f C.Ω := hcont f hf
    have w363611 : ContinuousOn (φ + (m : ℝ) • C.α) C.Ω := hφ.add (continuousOn_const.smul hα)
    have hg : ContinuousOn (fun x => Real.toNNReal (‖f x‖ ^ 2 *
        Real.exp (-(φ + (m : ℝ) • C.α) x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn
        ((hfc.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn w363611.neg))
    have w835561 : C.v296260 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(φ + (m : ℝ) • C.α) x))) =
        C.v296260 (fun x => ((Real.toNNReal (‖f x‖ ^ 2 *
          Real.exp (-(φ + (m : ℝ) • C.α) x)) : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [w835561]
    refine (w749115 _ hg).trans (forall_congr' fun i => ?_)
    refine w299443.w303389 (σ := σ i) (ψ := φ + (m : ℝ) • C.α) (φ := φ) l
      (w234761 i).1 hr (β i)
      (w938110 f i hf) (w363611.comp (w617200 i) (w344819 i)) m
      (fun s hs => ?_) (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w166840.α, w142498, Fin.sum_univ_one,
      ((w234761 i).2.2.2 s hs).2]

end w439130.w705092.v028199
