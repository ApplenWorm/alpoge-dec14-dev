import P.M50531

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open MeasureTheory Filter Topology Set Pointwise
open scoped ENNReal
variable {𝒢 : Type} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢]
  [BorelSpace 𝒢] (ν : Measure 𝒢)

theorem w361913 (Γ : Subgroup 𝒢) [DiscreteTopology Γ] : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
theorem w554751 (Γ : Subgroup 𝒢) [DiscreteTopology Γ] : ∃ F, IsFundamentalDomain Γ F ν := by
  classical
  obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ))
  obtain ⟨V', hV', s⟩ := exists_nhds_split_inv (hW.mem_nhds (show (1 : 𝒢) ∈ W from e.ge (mem_singleton (1 : Γ))))
  obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 hV'
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq 𝒢
  have o : ∀ i (γ : Γ), IsOpen {g | γ.1 * g / d i ∈ V} := fun i γ => v2.preimage (by fun_prop)
  refine ⟨⋃ i, {g | (1 : Γ).1 * g / d i ∈ V} ∩ ⋂ j < i, (⋃ γ : Γ, {g | γ.1 * g / d j ∈ V})ᶜ, .mk' (MeasurableSet.iUnion fun i =>
    (o i 1).measurableSet.inter (.iInter fun j => .iInter fun _ => (isOpen_iUnion (o j)).measurableSet.compl)).nullMeasurableSet fun x => ?_⟩
  have ex : ∃ i, ∃ γ : Γ, γ.1 * x / d i ∈ V := (hd.exists_mem_open (s := {y | x / y ∈ V}) (v2.preimage (by fun_prop))
    ⟨x, by simpa using v3⟩).imp fun i h => ⟨1, by simpa using h⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec ex
  simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq, not_exists, OneMemClass.coe_one, one_mul,
    Subgroup.smul_def, smul_eq_mul]
  refine ⟨γ, ⟨_, hγ, fun j l δ h => Nat.find_min ex l ⟨δ * γ, by simpa [mul_assoc] using h⟩⟩, fun δ ⟨i, a, b⟩ => ?_⟩
  obtain rfl : Nat.find ex = i := (Nat.find_min' ex ⟨δ, a⟩).eq_or_lt.resolve_right fun l => b _ l (γ * δ⁻¹) (by simpa [mul_assoc] using hγ)
  exact div_eq_one.1 (e.le (show ((δ / γ : Γ) : 𝒢) ∈ W by simpa using s _ (v1 a) _ (v1 hγ)))

theorem w262909 : w135490 := by
  intro 𝒢 _ _ _ _ _ _ _ _ ν _ Γ _
  have := w361913 Γ
  refine (w554751 ν Γ).imp fun F h => ⟨h, fun B B' m w734432 w511153 mul => ?_⟩
  let c : ℕ → 𝒢 → ℝ≥0∞ := fun i x => ∑' γ : Γ, (B' i).indicator 1 (γ • x)
  have mm : ∀ i (γ : Γ), Measurable fun x => (B' i).indicator (1 : 𝒢 → ℝ≥0∞) (γ • x) := fun i γ =>
    (measurable_one.indicator (w734432 i)).comp (measurable_const_mul γ.1)
  rw [← Measure.restrict_apply_univ]
  refine ((measure_mono (t := ⋃ i, {x | 0 < m i ∧ m i ≤ c i x}) fun x _ => ?_).trans (measure_iUnion_le _)).trans
    (ENNReal.tsum_le_tsum fun i => ?_)
  · obtain ⟨γ, g, i, p, b⟩ := w511153 x
    obtain ⟨T, t1, t2⟩ := exists_subset_encard_eq (mul i _ b)
    have := (finite_of_encard_eq_coe t2).fintype
    refine mem_iUnion.2 ⟨i, p, le_trans (ge_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun t : T => (⟨t.1 * γ, mul_mem (t1 t.2).1 g⟩ : Γ)) (fun a b e => Subtype.ext (by simpa using e)) _)⟩
    rw [encard_eq_coe_toFinset_card, Nat.cast_inj, toFinset_card] at t2
    rw [tsum_fintype, Finset.sum_congr rfl fun t _ => indicator_of_mem (show t.1 * γ * x ∈ B' i from mul_assoc t.1 γ x ▸ (t1 t.2).2) _]
    simp [t2]
  by_cases p : 0 < m i
  swap
  · simp [p]
  simp only [p, true_and]
  refine (meas_ge_le_lintegral_div (Measurable.ennreal_tsum (mm i)).aemeasurable (Nat.cast_ne_zero.2 p.ne') (ENNReal.natCast_ne_top _)).trans_eq ?_
  rw [lintegral_tsum fun γ => (mm i γ).aemeasurable, ← h.lintegral_eq_tsum'', lintegral_indicator_one (w734432 i)]

theorem v498322 [ν.IsMulLeftInvariant] {L L' : Subgroup 𝒢} [Countable L] (le : L' ≤ L) {F F' : Set 𝒢} (h : IsFundamentalDomain L F ν)
    (h' : IsFundamentalDomain L' F' ν) {S : Set 𝒢} (s : ∀ γ ∈ L, ∀ x, γ * x ∈ S ↔ x ∈ S) :
    ν (S ∩ F') = (∑' _ : L ⧸ L'.subgroupOf L, 1) * ν (S ∩ F) := by
  have : Countable L' := (Subgroup.inclusion_injective le).countable
  have b : Function.Bijective fun p : (L ⧸ L'.subgroupOf L) × L' => Subgroup.inclusion le p.2 * p.1.out⁻¹ := by
    refine ⟨fun ⟨q, a⟩ ⟨q', a'⟩ e => ?_, fun γ => ?_⟩
    · obtain rfl : q = q' := by
        rw [← q.out_eq, ← q'.out_eq]
        refine QuotientGroup.eq.2 ?_
        rw [show q.out⁻¹ * q'.out = Subgroup.inclusion le (a⁻¹ * a') by
          rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc]; exact (mul_inv_eq_iff_eq_mul.1 e.symm).symm]
        exact (a⁻¹ * a').2
      exact congrArg _ (Subgroup.inclusion_injective le (mul_right_cancel e))
    · obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (L'.subgroupOf L) γ⁻¹
      exact ⟨(QuotientGroup.mk γ⁻¹, ⟨a.1.1, a.2⟩), mul_inv_eq_iff_eq_mul.2 (by rw [e, mul_inv_cancel_left]; rfl)⟩
  rw [h.measure_eq_tsum', ← (Equiv.ofBijective _ b).tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q => ?_
  rw [one_mul, ← measure_smul ν q.out⁻¹ (S ∩ F), h'.measure_eq_tsum]
  refine tsum_congr fun a => congrArg ν (Set.ext fun x => ?_)
  have := s _ (mul_mem q.out.2 (le a⁻¹.2)) x
  simp only [Equiv.ofBijective_apply, mem_inter_iff, mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, smul_eq_mul, mul_inv_rev, inv_inv,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, mul_assoc] at this ⊢
  tauto

end w581521.w926680.M
