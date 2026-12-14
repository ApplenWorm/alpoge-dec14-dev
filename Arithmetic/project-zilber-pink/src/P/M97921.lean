import P.M92662

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open MeasureTheory Filter Topology Set BoundedContinuousFunction
variable {𝒢 : Type} [Group 𝒢]
def w813652 (L : Subgroup 𝒢) (f : 𝒢 → ℝ) : Prop := ∀ γ ∈ L, ∀ x, f (γ * x) = f x
theorem w691979 {L L' : Subgroup 𝒢} (h : L'.relIndex L ≠ 0) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → L), 0 < Fintype.card Q ∧
    ∀ f, w813652 L' f → w813652 L fun x => ∑ q, f ((r q).1⁻¹ * x) := by
  have := Subgroup.fintypeOfIndexNeZero h
  refine ⟨L ⧸ L'.subgroupOf L, this, Quotient.out, Fintype.card_pos, fun f i γ g x => ?_⟩
  beta_reduce
  rw [← Equiv.sum_comp (MulAction.toPerm (⟨γ, g⟩ : L))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (L'.subgroupOf L) ((⟨γ, g⟩ : L) • q.out)
  rw [MulAction.Quotient.coe_smul_out] at e
  rw [MulAction.toPerm_apply, e, ← i _ a.2]
  simp [mul_assoc]
variable [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢] [SecondCountableTopology 𝒢]
  [MeasurableSpace 𝒢] [BorelSpace 𝒢] {ν : Measure 𝒢} [ν.IsHaarMeasure] {L L' : Subgroup 𝒢} {F F' : Set 𝒢} {f κ : 𝒢 → ℝ}

theorem w464008 [Countable L] (le : L' ≤ L) (h : IsFundamentalDomain L F ν) (h' : IsFundamentalDomain L' F' ν) (t : ν F' ≠ ⊤)
    (m : Measurable f) (i : w813652 L f) : ⨍ x in F', f x ∂ν = ⨍ x in F, f x ∂ν := by
  have : Countable L' := (Subgroup.inclusion_injective le).countable
  have k := fun S => v498322 ν le h h' (S := S)
  generalize (∑' _ : L ⧸ L'.subgroupOf L, 1 : ENNReal) = c at k
  have u := k univ fun _ _ _ => Iff.rfl
  rw [univ_inter, univ_inter] at u
  have e : (ν.restrict F').map f = c • (ν.restrict F).map f := Measure.ext fun S s => by
    rw [Measure.smul_apply, Measure.map_apply m s, Measure.map_apply m s, Measure.restrict_apply (m s), Measure.restrict_apply (m s)]
    exact k _ fun γ g x => by rw [mem_preimage, i γ g x, mem_preimage]
  have c0 : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨fun z => h'.measure_ne_zero (NeZero.ne ν) (by rw [u, z, zero_mul]),
    fun z => t (by rw [u, z, ENNReal.top_mul (h.measure_ne_zero (NeZero.ne ν))])⟩
  have im : ∀ E, ∫ x in E, f x ∂ν = ∫ y, y ∂(ν.restrict E).map f := fun E => (integral_map m.aemeasurable aestronglyMeasurable_id).symm
  rw [setAverage_eq, setAverage_eq, im, im, e, integral_smul_measure, measureReal_def, u, ENNReal.toReal_mul, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ c0, one_mul, measureReal_def]
theorem v588094 [Countable L] {α : 𝒢} (le : ∀ γ ∈ L', α⁻¹ * γ * α ∈ L) (h : IsFundamentalDomain L F ν) (h' : IsFundamentalDomain L' F' ν)
    (t : ν F' ≠ ⊤) (m : Measurable f) (i : w813652 L f) : ⨍ x in F', f (α⁻¹ * x) ∂ν = ⨍ x in F, f x ∂ν := by
  have b : Function.Bijective fun γ : L => (⟨α * γ * α⁻¹, by simp [Subgroup.mem_comap, mul_assoc]⟩ :
      L.comap (MulAut.conj α⁻¹).toMonoidHom) :=
    ⟨fun a b e => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e))), fun γ => ⟨⟨_, γ.2⟩, Subtype.ext (by simp [mul_assoc])⟩⟩
  have := b.2.countable
  have p := measurePreserving_mul_left ν α⁻¹
  rw [w464008 (fun γ g => by simpa [Subgroup.mem_comap] using le γ g) (h.preimage_of_equiv p.quasiMeasurePreserving b fun γ x =>
    show α⁻¹ * (α * γ * α⁻¹ * x) = γ * (α⁻¹ * x) by group) h' t (f := fun x => f (α⁻¹ * x)) (m.comp p.measurable) fun γ g x => by
      simpa [mul_assoc] using i _ g (α⁻¹ * x), setAverage_eq, setAverage_eq, p.setIntegral_preimage_emb (measurableEmbedding_mulLeft _),
    measureReal_def, measure_preimage_mul, measureReal_def]
theorem v569334 (L : Subgroup 𝒢) [DiscreteTopology L] (c : Continuous κ) (s : HasCompactSupport κ) : ∃ K : 𝒢 → 𝒢 →ᵇ ℝ,
    (Continuous fun p : 𝒢 × 𝒢 => K p.1 p.2) ∧ ∀ g, w813652 L (K g) ∧ ∀ x, K g x = ∑' l : L, κ (g⁻¹ * (l * x)) := by
  have w384715 : LocallyFinite fun l : L => Function.support fun p : 𝒢 × 𝒢 => κ (p.1⁻¹ * (l * p.2)) := fun p => by
    obtain ⟨N, n1, w570428⟩ := exists_compact_mem_nhds p
    have := isCompact_iff_finite.1 ((Subgroup.isClosed_of_discrete (U := L)).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((n1.prod s.isCompact).image (f := fun q => q.1.1 * q.2 * q.1.2⁻¹) (by fun_prop)))
    refine ⟨N, w570428, this.subset ?_⟩
    rintro l ⟨q, a, b⟩
    exact ⟨(q, q.1⁻¹ * (l * q.2)), ⟨b, subset_tsupport κ a⟩, by simp⟩
  have w130284 : Continuous fun p : 𝒢 × 𝒢 => ∑' l : L, κ (p.1⁻¹ * (l * p.2)) :=
    (continuous_finsum (fun l => by fun_prop) w384715).congr fun p => (tsum_eq_finsum (w384715.point_finite p)).symm
  have w136914 : ∀ g, w813652 L fun x => ∑' l : L, κ (g⁻¹ * (l * x)) := fun g γ m x =>
    (tsum_congr fun l => by simp [mul_assoc]).trans ((Equiv.mulRight (⟨γ, m⟩ : L)).tsum_eq fun l : L => κ (g⁻¹ * (l * x)))
  have c1 := fun g => w130284.comp (Continuous.prodMk_right g)
  choose C hC using fun g => (s.isCompact.image (continuous_const_mul g)).exists_bound_of_continuousOn (c1 g).continuousOn
  refine ⟨fun g => ofNormedAddCommGroup _ (c1 g) |C g| fun x => ?_, w130284, fun g => ⟨w136914 g, fun _ => rfl⟩⟩
  by_cases! z : ∀ l : L, κ (g⁻¹ * (l * x)) = 0
  · simp [z]
  obtain ⟨l, z⟩ := z
  exact (congrArg norm (w136914 g l l.2 x)).ge.trans ((hC g _ ⟨_, subset_tsupport _ z, by simp⟩).trans (le_abs_self _))
theorem w908866 [Countable L] (h : IsFundamentalDomain L F ν) (c : Continuous κ) (s : HasCompactSupport κ) (m : Continuous f) (i : w813652 L f)
    (g : 𝒢) : ∫ x in F, f x * ∑' l : L, κ (g⁻¹ * (l * x)) ∂ν = ∫ x, f (g * x) * κ x ∂ν := by
  have w130284 : Continuous fun x => f x * κ (g⁻¹ * x) := by fun_prop
  have n := w130284.integrable_of_hasCompactSupport (μ := ν) (s.comp_homeomorph (Homeomorph.mulLeft g⁻¹)).mul_left
  have e := integral_mul_left_eq_self (μ := ν) (fun x => f x * κ (g⁻¹ * x)) g
  simp only [inv_mul_cancel_left] at e
  rw [e, h.integral_eq_tsum'' _ n]
  exact (integral_congr_ae (.of_forall fun x => tsum_mul_left.symm.trans (tsum_congr fun l : L => congrArg (· * _) (i l l.2 x).symm))).trans
    (integral_tsum (f := fun (l : L) x => f (l * x) * κ (g⁻¹ * (l * x))) (fun l => (w130284.comp (continuous_const_mul l.1)).aestronglyMeasurable)
      ((h.lintegral_eq_tsum'' _).symm.trans_ne n.2.ne))

end w581521.w926680.M
