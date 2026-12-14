import Mathlib

set_option autoImplicit false

noncomputable section

open Topology MeasureTheory Set Filter

namespace w675311.w026020

theorem w361913 {E J : Type} [MeasurableSpace E] [Countable J] (μ : Measure E) (S : J → Set E) (V : Set E) (m : ℕ)
    (hS : ∀ j, MeasurableSet (S j) ∧ S j ⊆ V) (h : ∀ w, {j | w ∈ S j}.encard ≤ m) : ∑' j, μ (S j) ≤ m * μ V := by
  have e : ∀ j, μ (S j) = ∫⁻ w, (S j).indicator 1 w ∂μ := fun j => (lintegral_indicator_one (hS j).1).symm
  simp only [e]
  rw [← lintegral_tsum fun j => (measurable_one.indicator (hS j).1).aemeasurable, ← measure_toMeasurable V,
    ← lintegral_indicator_const (measurableSet_toMeasurable μ V)]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ toMeasurable μ V
  · have e2 : ∑' j, (S j).indicator (1 : E → ENNReal) w = ∑' _ : {j | w ∈ S j}, (1 : ENNReal) :=
      (tsum_subtype {j | w ∈ S j} fun _ => (1 : ENNReal)).symm
    rw [indicator_of_mem hw, e2, ENNReal.tsum_set_one]
    exact (ENat.toENNReal_le.2 (h w)).trans_eq (ENat.toENNReal_coe m)
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun j => ?_) bot_le
    exact indicator_of_notMem (fun c => hw (subset_toMeasurable μ V ((hS j).2 c))) _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem v232785 (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) : (Matrix.of fun a b => A (Pi.single a 1) b).det = A.det := by
  rw [← Matrix.det_transpose, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

theorem w947803 (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖(Matrix.of fun a b => A (Pi.single a 1) b).det‖ₑ ^ 2 := by
  have e : (A.restrictScalars ℝ).det = Algebra.norm ℝ A.det :=
    LinearMap.det_restrictScalars (R := ℝ) (f := (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)))
  rw [e, v232785, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [DecidableEq ι] in
theorem v738330 (u : (ι → ℂ) → ι → ℂ) : ∃ W : ℕ → Set (ι → ℂ), (∀ n, IsOpen (W n) ∧ InjOn u (W n)) ∧
    ∀ z, AnalyticAt ℂ u z → (fderiv ℂ u z).det ≠ 0 → ∃ n, z ∈ W n := by
  obtain ⟨W, hW⟩ := (((TopologicalSpace.countable_countableBasis (ι → ℂ)).mono
    (sep_subset _ fun B => InjOn u B)).insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨W, fun n => ?_, fun z a d => ?_⟩
  · rcases hW.ge (mem_range_self n) with e | e
    · rw [e]
      exact ⟨isOpen_empty, injOn_empty u⟩
    · exact ⟨TopologicalSpace.isOpen_of_mem_countableBasis e.1, e.2⟩
  · have s : HasStrictFDerivAt u
        ((fderiv ℂ u z).toContinuousLinearEquivOfDetNeZero d : (ι → ℂ) →L[ℂ] (ι → ℂ)) z := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact a.hasStrictFDerivAt
    obtain ⟨B, w747348, w583709, w462446⟩ := (TopologicalSpace.isBasis_countableBasis (ι → ℂ)).mem_nhds_iff.1 s.eventually_left_inverse
    obtain ⟨n, e⟩ := hW.le (mem_insert_of_mem _ ⟨w747348, LeftInvOn.injOn fun x hx => w462446 hx⟩)
    exact ⟨n, e ▸ w583709⟩

theorem w497879 (D : Set (ι → ℂ)) (u : (ι → ℂ) → ι → ℂ) (hD : MeasurableSet D) (hu : ∀ z ∈ D, AnalyticAt ℂ u z) :
    ∃ (P : ℕ → Set (ι → ℂ)) (x : (ι → ℂ) → ℕ), (∀ n, P n ⊆ D ∧ MeasurableSet (u '' P n) ∧ ∀ z ∈ P n, x z = n) ∧
      ∫⁻ z in D, ‖(Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ ∑' n, volume (u '' P n) := by
  classical
  obtain ⟨W, w247127, w187560⟩ := v738330 u
  have m : ∀ n, MeasurableSet (D ∩ disjointed W n) := fun n =>
    hD.inter (MeasurableSet.disjointed (fun n => (w247127 n).1.measurableSet) n)
  have d : ∀ n, ∀ z ∈ D ∩ disjointed W n,
      HasFDerivWithinAt u ((fderiv ℂ u z).restrictScalars ℝ) (D ∩ disjointed W n) z := fun n z hz =>
    ((hu z hz.1).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have i : ∀ n, InjOn u (D ∩ disjointed W n) := fun n => (w247127 n).2.mono fun z hz => disjointed_subset W n hz.2
  refine ⟨fun n => D ∩ disjointed W n, fun z => if h : ∃ n, z ∈ disjointed W n then h.choose else 0,
    fun n => ⟨inter_subset_left, measurable_image_of_fderivWithin (m n) (d n) (i n), fun z hz => ?_⟩, ?_⟩
  · have h : ∃ n, z ∈ disjointed W n := ⟨n, hz.2⟩
    refine (dif_pos h).trans ?_
    by_contra ne
    exact disjoint_left.1 (disjoint_disjointed W ne) h.choose_spec hz.2
  · refine le_trans ?_ ((lintegral_iUnion_le (μ := volume) (fun n => D ∩ disjointed W n)
      fun z => ‖(Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det‖ₑ ^ 2).trans_eq (tsum_congr fun n => ?_))
    · rw [← lintegral_indicator hD, ← lintegral_indicator (MeasurableSet.iUnion m)]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        by_cases h0 : (fderiv ℂ u z).det = 0
        · rw [v232785, h0]
          simp
        · obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_disjointed.ge (mem_iUnion.2 (w187560 z (hu z hz) h0)))
          rw [indicator_of_mem (show z ∈ ⋃ n, D ∩ disjointed W n from mem_iUnion.2 ⟨n, hz, hn⟩)]
      · rw [indicator_of_notMem hz]
        exact bot_le
    · rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (m n) (d n) (i n)]
      exact lintegral_congr fun z => (w947803 _).symm

theorem w787435 (D : ℕ → Set (ι → ℂ)) (u : ℕ → (ι → ℂ) → ι → ℂ) (V : Set (ι → ℂ)) (m : ℕ)
    (h : ∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, AnalyticAt ℂ (u i) z ∧ u i z ∈ V)
    (hm : ∀ w, {q : ℕ × (ι → ℂ) | q.2 ∈ D q.1 ∧ u q.1 q.2 = w}.encard ≤ m) :
    ∑' i, ∫⁻ z in D i, ‖(Matrix.of fun a b => fderiv ℂ (u i) z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ m * volume V := by
  choose P x p1 p2 using fun i => w497879 (D i) (u i) (h i).1 fun z hz => ((h i).2 z hz).1
  refine (ENNReal.tsum_le_tsum p2).trans ?_
  rw [← ENNReal.tsum_prod (f := fun i n => volume (u i '' P i n))]
  refine w361913 volume (fun j : ℕ × ℕ => u j.1 '' P j.1 j.2) V m (fun j => ⟨(p1 _ _).2.1, ?_⟩) fun w => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ((h _).2 z ((p1 _ _).1 hz)).2
  · refine le_trans (encard_le_encard ?_) ((encard_image_le (fun q : ℕ × (ι → ℂ) => (q.1, x q.1 q.2)) _).trans (hm w))
    rintro ⟨i, n⟩ ⟨z, hz, e⟩
    exact ⟨(i, z), ⟨(p1 i n).1 hz, e⟩, Prod.ext rfl ((p1 i n).2.2 z hz)⟩

end w675311.w026020
