import P.M61363
import P.M17041

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

open w438592.w322583.w099634

private def w952566 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def w112940 (a t : ℝ) : ℝ := 2 * w952566 (Real.log (a + 2 - t)⁻¹)

private def w691767 (a K t : ℝ) : ℝ := K * w952566 ((a + 2 - t)⁻¹ - 1 / 2)

private lemma w884972 (x : ℝ) : HasDerivAt w952566 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma w717531 : ContDiff ℝ ∞ w952566 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (w884972 x).differentiableAt, ?_⟩
  have h : deriv w952566 = Real.smoothTransition := funext fun x => (w884972 x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma w918469 {x : ℝ} (hx : x ≤ 0) : w952566 x = 0 := by
  unfold w952566
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma w708485 (x : ℝ) : 0 ≤ w952566 x := by
  rcases le_total x 0 with hx | hx
  · rw [w918469 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma w929857 {x : ℝ} (hx : 0 ≤ x) : w952566 x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold w952566
  simpa using h

private lemma w607140 {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ w952566 x := by
  unfold w952566
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma w769373 (x : ℝ) : x - 1 ≤ w952566 x := by
  rcases le_total x 1 with hx | hx
  · linarith [w708485 x]
  · have h := w607140 zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma w441674 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma w419400 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (w441674 ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma w851728 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (w112940 a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((w884972 _).comp t (w419400 ht)).const_mul 2

private lemma w806898 {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (w691767 a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((w884972 _).comp t ((w441674 ht).sub_const (1 / 2))).const_mul K

private lemma w428399 {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (w112940 a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (w717531.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma w465207 {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (w691767 a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (w717531.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma w669355 {a t : ℝ} (ht : t ≤ a + 1) : w112940 a t = 0 := by
  unfold w112940
  rw [w918469, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma w891146 {a K t : ℝ} (ht : t ≤ a) : w691767 a K t = 0 := by
  unfold w691767
  rw [w918469, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma w397237 (a t : ℝ) : 0 ≤ w112940 a t :=
  mul_nonneg zero_le_two (w708485 _)

private lemma w087313 {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (w112940 a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : w112940 a t = 2 * w952566 (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := w769373 (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + w112940 a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (w112940 a t) := Real.exp_add _ _

private lemma w239890 {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * w112940 a t ≤ w691767 a K t ∧
    2 * deriv (w112940 a) t ^ 2 * M ≤ deriv (w691767 a K) t ∧
    0 ≤ deriv (w691767 a K) t ∧ 0 ≤ deriv (deriv (w691767 a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with w428303
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with w298899
  have w055818 := Real.smoothTransition.nonneg (u - 1 / 2)
  have w141532 := Real.smoothTransition.nonneg L
  have w797889 := Real.smoothTransition.le_one L
  have hχ' : deriv (w691767 a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (w806898 ht).deriv
  have hκ' : deriv (w112940 a) t = 2 * (Real.smoothTransition L * u) :=
    (w851728 ht).deriv
  have w338120 : 0 ≤ deriv (w691767 a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg w055818 (sq_nonneg _))
  have w000881 : deriv (w691767 a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (w806898 hs).deriv
  have w592180 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((w592180.comp t ((w441674 ht).sub_const (1 / 2))).mul
    ((w441674 ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, w338120, ?_⟩
  · by_cases w445726 : L ≤ 0
    · rw [show w112940 a t = 0 from by
        show 2 * w952566 L = 0
        rw [w918469 w445726, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (w708485 _)
    · have w445726 := not_le.mp w445726
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr w445726)
      have h1 : w952566 L ≤ L := w929857 w445726.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := w607140 (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * w952566 (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * w952566 L) ≤ K * w952566 (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases w445726 : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos w445726]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg w055818 (sq_nonneg _))
    · have w445726 := not_le.mp w445726
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr w445726)
      have w221939 : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ w141532 w797889
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w221939 (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [w000881.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma w439455 : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma w933805 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {ρ : v506607 n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → v506607 n → ℝ) (b : ℝ), (∀ k, w553128 {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (w112940 a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := w439455
  have w770969 : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen w976298 (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with w119769
  have hU : IsOpen U := w770969.isOpen_inter_preimage w976298 isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have w764248 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (w976298.mem_nhds hy.1)
  have w463900 : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (w764248 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → v506607 n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((w463900 y hy).sub contDiffAt_const))
  obtain ⟨w176945, hKc⟩ : ∃ w176945 : ℕ → Set (v506607 n),
      ∀ k, w176945 k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have w225599 : ∀ k, IsClosed (w176945 k) := fun k => by
    rw [hKc]
    exact (w770969.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have w812816 : ∀ k, IsCompact (w176945 k) := fun k =>
    hS.of_isClosed_subset (w225599 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, w176945 k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, w239573⟩ : ∃ η : ℕ → v506607 n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have w579418 : ∀ k z, z ∉ w176945 k → η k z = 0 := by
    intro k z hz
    rw [w239573]
    by_cases w453528 : z ∈ U
    · rw [Set.indicator_of_mem w453528, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨w453528.1, w453528.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z w453528)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [w453528]
  have w565943 : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [w239573]
    exact Set.indicator_of_mem hz _
  have w888365 : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (w565943 k z hz)
    · have w769612 : z ∉ w176945 k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(w225599 k).isOpen_compl.mem_nhds w769612] with w hw
        exact w579418 k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (w888365 k)
  · exact HasCompactSupport.intro (w812816 k) fun z hz => by simp [w579418 k z hz]
  · refine (closure_minimal ?_ (w225599 k)).trans (hKU k)
    intro z hz
    by_contra w769612
    exact hz (by simp [w579418 k z w769612])
  · rw [w239573]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have w457600 : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((w764248 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub w457600).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(w565943 k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := w087313 (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (w112940 a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (w112940 a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (w463900 y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz w579332 k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := w579332
    have w058584 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [w239573, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma w660322 {U S : Set (v506607 n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : v506607 n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : v296260 U f w < ⊤ := by
  unfold v296260
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma w876393 {U V : Set (v506607 n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : v506607 n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    v296260 U f w ≤ v296260 V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem w514549 : w322583 := by
  intro hL hT n Ω Q g F φ₀ w976298 hQ w396024 hD
  obtain ⟨w448214, ρ₀, w150613, w558382, w639575⟩ := w976298
  obtain ⟨hg, hφ₀, hF, w113497⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + w142498 z) Ω := w150613.add w069511.contDiffOn
  have w770969 : ContinuousOn (fun z => ρ₀ z + w142498 z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + w142498 y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (w770969.mono w396024)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + w142498 y ≤ a + 2} := by
    have hK := w639575 (a + 2)
    have w478351 : {y ∈ Ω | ρ₀ y + w142498 y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + w142498 z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [w584610 y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [w478351]
    exact hK.of_isClosed_subset ((w770969.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (v506607 n) := {y ∈ Ω | ρ₀ y + w142498 y < a + 2} with w351226
  have w940304 : IsOpen Ω' := w770969.isOpen_inter_preimage w448214 isOpen_Iio
  have w947377 : Ω' ⊆ Ω := fun y hy => hy.1
  have w936219 : Ω' ⊆ {y ∈ Ω | ρ₀ y + w142498 y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have w545753 : Q ⊆ Ω' := fun y hy => ⟨w396024 hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, w140021⟩ := hS.exists_bound_of_continuousOn
    ((w217687 w448214 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with w357003
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', w142498 (fun j => v809484 (fun z => ((ρ₀ z + w142498 z : ℝ) : ℂ)) y (w984732 j)) ≤ M := by
    intro y hy
    have := w140021 y (w936219 hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with w423438
  have hwc : ∀ y ∈ Ω', 2 * w112940 a (ρ₀ y + w142498 y) ≤ w691767 a K (ρ₀ y + w142498 y) ∧
      2 * deriv (w112940 a) (ρ₀ y + w142498 y) ^ 2 * M ≤ deriv (w691767 a K) (ρ₀ y + w142498 y) ∧
      0 ≤ deriv (w691767 a K) (ρ₀ y + w142498 y) ∧
      0 ≤ deriv (deriv (w691767 a K)) (ρ₀ y + w142498 y) := fun y hy => w239890 hM hy.2
  have w046161 : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + w142498 z) y := fun y hy =>
    (hρ y hy).contDiffAt (w448214.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => w112940 a (ρ₀ z + w142498 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := w112940 a) y (w428399 (a := a) hy.2) (w046161 y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => w691767 a K (ρ₀ z + w142498 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := w691767 a K) y (w465207 (a := a) hy.2) (w046161 y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) Ω' :=
    (hφ₀.mono w947377).add hχ
  have w643026 : w557413 Ω' g F φ₀ :=
    ⟨hg.mono w947377, hφ₀.mono w947377, hF.mono w947377, fun y hy => w113497 y (w947377 hy)⟩
  have w052155 : ∀ y ∈ Ω', ∀ v, w292380 φ₀ y v + 2 * w142498 (fun j => v809484 (fun z =>
      ((w112940 a (ρ₀ z + w142498 z) : ℝ) : ℂ)) y (w984732 j)) * w142498 v ≤
        w292380 (fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have w296302 : ContDiffAt ℝ ∞ ρ₀ y := (w150613 y hy.1).contDiffAt (w448214.mem_nhds hy.1)
    have w185389 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (w448214.mem_nhds hy.1)
    have w221749 : ContDiffAt ℝ ∞ (w691767 a K) (ρ₀ y + w142498 y) := w465207 (a := a) hy.2
    have e1 : w292380 (fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) y v =
        w292380 φ₀ y v + w292380 (w691767 a K ∘ fun z => ρ₀ z + w142498 z) y v :=
      w931118 (g := w691767 a K ∘ fun z => ρ₀ z + w142498 z) (w185389.of_le h2)
        ((ContDiffAt.comp (g := w691767 a K) y w221749 (w046161 y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (v506607 n) (w691767 a K) (fun z => ρ₀ z + w142498 z) y v ((w046161 y hy.1).of_le h2)
      (w221749.of_le h2)
    have w694113 : w292380 (fun z => ρ₀ z + w142498 z) y v = w292380 ρ₀ y v + w292380 w142498 y v :=
      w931118 (w296302.of_le h2) (w069511.contDiffAt.of_le h2) v
    have w033666 : w292380 w142498 y v = w142498 v := (hL.2.2.2 n y v).1
    have w866973 : 0 ≤ w292380 ρ₀ y v := w558382 y hy.1 v
    have hdψ : w142498 (fun j => v809484 (fun z => ((w112940 a (ρ₀ z + w142498 z) : ℝ) : ℂ)) y (w984732 j)) =
        deriv (w112940 a) (ρ₀ y + w142498 y) ^ 2 *
          w142498 (fun j => v809484 (fun z => ((ρ₀ z + w142498 z : ℝ) : ℂ)) y (w984732 j)) := by
      rw [← w827006]
      congr 1
      funext j
      exact w534181 ((w046161 y hy.1).differentiableAt (by simp))
        ((w428399 hy.2).differentiableAt (by simp)).hasDerivAt (w984732 j)
    obtain ⟨-, w503105, w466624, w336380⟩ := hwc y hy
    have w967500 := hMb y hy
    have w573381 := w584610 v
    have hd := w584610 (fun j => v809484 (fun z => ((ρ₀ z + w142498 z : ℝ) : ℂ)) y (w984732 j))
    rw [e1, e2, w694113, w033666, hdψ]
    set κ' := deriv (w112940 a) (ρ₀ y + w142498 y)
    set χ' := deriv (w691767 a K) (ρ₀ y + w142498 y)
    have h5 : 2 * (κ' ^ 2 * w142498 (fun j => v809484 (fun z => ((ρ₀ z + w142498 z : ℝ) : ℂ)) y (w984732 j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have w911673 := mul_le_mul_of_nonneg_right h5 w573381
    have h7 : 0 ≤ deriv (deriv (w691767 a K)) (ρ₀ y + w142498 y) *
        ‖v809484 (fun z => ((ρ₀ z + w142498 z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg w336380 (by positivity)
    nlinarith [mul_nonneg w466624 w866973]
  obtain ⟨η, b, w387727, w527486, w368860⟩ := w933805 w448214 hρ hS
  have w696798 : ∀ y, ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) -
      2 • fun z => w112940 a (ρ₀ z + w142498 z)) y =
        φ₀ y + (w691767 a K (ρ₀ y + w142498 y) - 2 * w112940 a (ρ₀ y + w142498 y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have w254583 : ∀ y, ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) -
      fun z => w112940 a (ρ₀ z + w142498 z)) y =
        φ₀ y + (w691767 a K (ρ₀ y + w142498 y) - w112940 a (ρ₀ y + w142498 y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have w328243 : ∀ y ∈ Ω', 0 ≤ w691767 a K (ρ₀ y + w142498 y) - 2 * w112940 a (ρ₀ y + w142498 y) ∧
      0 ≤ w691767 a K (ρ₀ y + w142498 y) - w112940 a (ρ₀ y + w142498 y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := w397237 a (ρ₀ y + w142498 y)
    constructor <;> linarith
  have w783857 : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (w783857.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (w142498 fun j => w117638 g y (w984732 j)) * Real.exp (-φ₀ y)) Ω :=
    (w217687 w448214 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : v296260 Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) -
      2 • fun z => w112940 a (ρ₀ z + w142498 z)) < ⊤ := by
    refine w660322 (C := C₁) w940304 w936219 hS fun y hy => ?_
    rw [w696798]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (w691767 a K (ρ₀ y + w142498 y) - 2 * w112940 a (ρ₀ y + w142498 y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(w328243 y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (w936219 hy))
  have w304552 : v296260 Ω' (fun y => w142498 fun j => w117638 g y (w984732 j))
      ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) - fun z => w112940 a (ρ₀ z + w142498 z)) < ⊤ := by
    refine w660322 (C := C₂) w940304 w936219 hS fun y hy => ?_
    rw [w254583]
    calc (w142498 fun j => w117638 g y (w984732 j)) *
          Real.exp (-(φ₀ y + (w691767 a K (ρ₀ y + w142498 y) - w112940 a (ρ₀ y + w142498 y))))
        ≤ (w142498 fun j => w117638 g y (w984732 j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(w328243 y hy).2])) (w584610 _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (w936219 hy))
  obtain ⟨h, hh, w749115⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z))
    (fun z => w112940 a (ρ₀ z + w142498 z)) w940304 w643026 hφ hψ w052155 ⟨η, b, w387727, w527486, w368860⟩ hm1 w304552
  refine ⟨h, hh.mono (interior_subset.trans w545753), ?_⟩
  have w662433 : ∀ y ∈ Q, w691767 a K (ρ₀ y + w142498 y) - 2 * w112940 a (ρ₀ y + w142498 y) = 0 := by
    intro y hy
    rw [w891146 (ha y hy), w669355 (by linarith [ha y hy])]
    ring
  calc v296260 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ v296260 Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) -
          2 • fun z => w112940 a (ρ₀ z + w142498 z)) := by
        refine w876393 isOpen_interior.measurableSet (interior_subset.trans w545753) fun y hy => ?_
        rw [w696798, w662433 y (interior_subset hy), add_zero]
    _ ≤ 2 * v296260 Ω' F ((fun z => φ₀ z + w691767 a K (ρ₀ z + w142498 z)) -
          2 • fun z => w112940 a (ρ₀ z + w142498 z)) := w749115
    _ ≤ 2 * v296260 Ω F φ₀ := by
        gcongr
        refine w876393 w940304.measurableSet w947377 fun y hy => ?_
        rw [w696798]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(w328243 y hy).1]))
          (w113497 y (w947377 hy)).1

end w439130.w772194
