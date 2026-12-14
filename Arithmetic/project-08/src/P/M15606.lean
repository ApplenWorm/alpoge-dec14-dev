module
public import P.M57101

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem w439925 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem w540258 (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def w800421 :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [w540258, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, w439925,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] w800421

private theorem w436923 : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] w436923

private theorem w673244 (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have w573381 : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    w540258, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log w573381]

private abbrev w563450 := AlgebraicClosure (w.adicCompletion F)

private noncomputable def w713602 :
    AlgebraicClosure F →ₐ[F] w563450 w :=
  IsAlgClosed.lift

private theorem w807526 : Function.Injective (w713602 w) :=
  (w713602 w).toRingHom.injective

private theorem w120389 {q : F[X]} (hq : q ≠ 0) {z : w563450 w}
    (hz : aeval z q = 0) : z ∈ Set.range (w713602 w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have w432456 : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (w713602 w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) w432456
  exact ⟨y, hy⟩

private theorem w520211 (τ : w563450 w ≃ₐ[w.adicCompletion F]
    w563450 w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, w713602 w (σ a) = τ (w713602 w a) := by
  let ι := w713602 w
  let g : AlgebraicClosure F →ₐ[F] w563450 w :=
    ((τ.restrictScalars F : w563450 w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := w120389 w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (w807526 w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (w807526 w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def w114811 : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (w563450 w) (w713602 w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (w563450 w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (w563450 w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (w807526 w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem w580480 {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (w713602 w a) =
      minpoly (w.adicCompletion F) (w713602 w b)) :
    w114811 w a = w114811 w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def w052380 : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (w713602 w (σ a)) =
    minpoly (w.adicCompletion F) (w713602 w a)}

private theorem w404024 (x : F) :
    w114811 w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (w563450 w), spectralNorm_extends]

private theorem w320487 (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ w052380 w, σ x = y) ∧
        w114811 w (∏ y ∈ s, y) = w114811 w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := w713602 w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have w481115 : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ w052380 w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (w563450 w)).mp hy
      obtain ⟨σ, hσ⟩ := w520211 w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], w807526 w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, w807526 w⟩ =
      (P.aroots (w563450 w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have w883883 := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero w481115, by rw [← w883883]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have w904699 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := w120389 w hq w904699
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, w807526 w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, w904699, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible w481115) hz
          (minpoly.monic w481115)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, w807526 w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := w563450 w)
        (minpoly.irreducible w481115).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := w673244 w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have w264725 : ∀ y ∈ s, w114811 w y = w114811 w x := fun y hy =>
    w580480 w (Finset.mem_filter.mp hy).2
  rw [w404024, hc, map_prod, Finset.prod_congr rfl w264725, Finset.prod_const, hcard]
  change spectralNorm K (w563450 w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos w481115).ne']

theorem w846858 : w453045 := by
  intro F _ _ w
  refine ⟨w114811 w, w052380 w, ?_, fun a => rfl, ?_, ?_, w320487 w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have w573381 : w.valuation F x ≠ 0 := by simpa using hx
    rw [w404024, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, w540258, ← WithZero.exp_log w573381, w439925, w698702, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact w580480 w (hσ a)

end Construction

end w387988
