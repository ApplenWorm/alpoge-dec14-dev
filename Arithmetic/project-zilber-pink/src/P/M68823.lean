import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w439130.w906888

open Filter Topology Pointwise

theorem w588461 {F : Type*} [Field F] [NumberField F] {r : ℝ≥0} (hr : 0 < r) :
    convexBodyLT F (fun _ => r) = Metric.ball 0 (r : ℝ) := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same, ball_pi _ (by exact_mod_cast hr),
    ball_pi _ (by exact_mod_cast hr)]
  rfl

theorem w277030 {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.Finite ∧
    ({a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.ncard : ℝ≥0∞) *
      (ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * volume (fundamentalDomain (latticeBasis F))) ≤
      2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
  set J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I hI
  set b := fractionalIdealLatticeBasis F J
  set D := fundamentalDomain b
  have hvol : volume D = ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) *
      volume (fundamentalDomain (latticeBasis F)) := by
    have := volume_fundamentalDomain_fractionalIdealLatticeBasis F J
    simp only [J, Units.val_mk0] at this
    exact this
  obtain ⟨c, hc0, w643909⟩ := (fundamentalDomain_isBounded b).subset_ball_lt 0 0
  have hlim : Tendsto (fun R : ℝ => (1 + c / R) ^ finrank ℚ F) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add this).pow (finrank ℚ F)
  have w000881 : ∀ᶠ R in atTop, (1 + c / R) ^ finrank ℚ F ≤ 2 ∧ 1 ≤ R :=
    (hlim.eventually (ge_mem_nhds one_lt_two)).and (eventually_ge_atTop 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp w000881
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨h2, hR1⟩ := hR₀ R hR
  have w157310 : 0 < R := by linarith
  set S := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}
  have hmem : ∀ a ∈ S, mixedEmbedding F a ∈
      Metric.ball 0 R ∩ (Submodule.span ℤ (Set.range b) : Set (mixedSpace F)) := by
    rintro a ⟨haI, haw⟩
    refine ⟨?_, ?_⟩
    · have := (convexBodyLT_mem F (fun _ => R.toNNReal)).mpr
        (by simpa [Real.coe_toNNReal _ w157310.le] using haw)
      rwa [w588461 (by simpa using w157310), Real.coe_toNNReal _ w157310.le] at this
    · exact (mem_span_fractionalIdealLatticeBasis F J).mpr ⟨a, by simpa [J] using haI, rfl⟩
  have w735149 : (Metric.ball (0 : mixedSpace F) R ∩
      (Submodule.span ℤ (Set.range b) : Set (mixedSpace F))).Finite :=
    setFinite_inter b Metric.isBounded_ball
  have hS : S.Finite := (w735149.preimage (mixedEmbedding_injective F).injOn).subset hmem
  refine ⟨hS, ?_⟩
  set P := hS.toFinset.image (mixedEmbedding F)
  have hcard : (S.ncard : ℝ≥0∞) = P.card := by
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective F),
      Set.ncard_eq_toFinset_card _ hS]
  have hP : ∀ p ∈ P, p ∈ Metric.ball (0 : mixedSpace F) R ∧
      p ∈ Submodule.span ℤ (Set.range b) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hmem a (hS.mem_toFinset.mp ha)
  have hdisj : (P : Set (mixedSpace F)).PairwiseDisjoint (fun p => p +ᵥ D) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    apply hpq
    have hfx : fract b (p + x) = x := by
      rw [fract_zSpan_add b x (hP p hp).2, (fract_eq_self (b := b)).mpr hx]
    have hfy : fract b (q + y) = y := by
      rw [fract_zSpan_add b y (hP q hq).2, (fract_eq_self (b := b)).mpr hy]
    simp only [vadd_eq_add] at hxy
    have hxy' : x = y := by rw [← hfx, ← hfy, hxy]
    subst hxy'
    exact (add_right_cancel hxy).symm
  have hsub : (⋃ p ∈ P, p +ᵥ D) ⊆ Metric.ball (0 : mixedSpace F) (R + c) := by
    simp only [Set.iUnion_subset_iff]
    rintro p hp _ ⟨x, hx, rfl⟩
    have h1 := (hP p hp).1
    have h3 := w643909 hx
    rw [Metric.mem_ball, dist_zero_right] at h1 h3 ⊢
    simp only [vadd_eq_add]
    exact (norm_add_le p x).trans_lt (add_lt_add h1 h3)
  have hD : MeasurableSet D := fundamentalDomain_measurableSet b
  have hsum : volume (⋃ p ∈ P, p +ᵥ D) = P.card * volume D := by
    rw [measure_biUnion_finset hdisj (fun p _ => hD.const_vadd p)]
    simp [measure_vadd]
  have w797648 : 0 < R + c := by linarith
  have hball : volume (Metric.ball (0 : mixedSpace F) (R + c)) =
      convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := by
    rw [← Real.coe_toNNReal _ w797648.le, ← w588461 (by simpa using w797648),
      convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal]
  have w688553 : (R + c) ^ finrank ℚ F ≤ 2 * R ^ finrank ℚ F := by
    have : R + c = R * (1 + c / R) := by field_simp
    rw [this, mul_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← hvol, hcard, ← hsum]
  calc volume (⋃ p ∈ P, p +ᵥ D) ≤ volume (Metric.ball (0 : mixedSpace F) (R + c)) :=
        measure_mono hsub
    _ = convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := hball
    _ ≤ 2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
      rw [← ENNReal.ofReal_pow w797648.le, ← ENNReal.ofReal_pow w157310.le, mul_comm (2 : ℝ≥0∞),
        mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal w688553

end w439130.w906888
