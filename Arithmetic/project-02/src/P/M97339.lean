import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w621208

theorem w100010 {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem w995454 {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have w304552 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have w802658 : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := w100010 _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem w673873 {K : Type} [Field K] [Algebra w687479 K] (X : Frame w687479 K) :
    Transcendental w687479 X.x := by
  show ¬IsAlgebraic w687479 X.x
  intro halg
  have hint : IsIntegral w687479 X.x := halg.isIntegral
  have w795580 := IsAlgClosed.degree_eq_one_of_irreducible w687479 (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one w687479 X.x w795580
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem w034281 (σ : w687479 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra w687479 ℂ := σ.toAlgebra
  have : IsScalarTower ℚ w687479 ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap w687479 ℂ).comp (algebraMap ℚ w687479))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := w687479) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem w399659 {K : Type} [Field K] [Algebra w687479 K] (x : K) (hx : Transcendental w687479 x)
    (σ : w687479 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : w687479⟮x⟯ →+* ℂ,
      ∀ p : Polynomial w687479, τ (Polynomial.aeval (AdjoinSimple.gen w687479 x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (w034281 σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : w687479⟮x⟯ →+* RatFunc w687479), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem v705769 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F w687479]
    [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F w687479 K]
    (X : Frame w687479 K) (hadj : adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : w687479 →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial w687479) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen w687479 X.x) p =
      Algebra.trace w687479⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : v106995 K₀ (σ.comp (algebraMap F w687479)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := w673873 X
  obtain ⟨τ, hτ⟩ := w399659 X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have w802658 : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional w687479⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace w687479⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra w687479⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero w687479⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap w687479 w687479⟮X.x⟯).injective
  have : Algebra.IsIntegral w687479⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable w687479⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have w226897 : ∀ (ψ : K →ₐ[w687479⟮X.x⟯] ℂ) (r : Polynomial w687479),
      ψ (algebraMap w687479⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen w687479 X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have w216979 : ∀ (ψ : K →ₐ[w687479⟮X.x⟯] ℂ) (r : Polynomial w687479),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom w687479 w687479⟮X.x⟯ K)
      (AdjoinSimple.gen w687479 X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, w226897]
  have w363611 : ∀ (ψ : K →ₐ[w687479⟮X.x⟯] ℂ) (c : w687479), ψ (algebraMap w687479 K c) = σ c := by
    intro ψ c
    have h := w216979 ψ (Polynomial.C c)
    simpa using h
  have w727385 : ∀ ψ : K →ₐ[w687479⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := w216979 ψ Polynomial.X
    simpa using h
  have w592256 := trace_eq_sum_embeddings ℂ (K := w687479⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at w592256
  simp only [map_pow, map_mul, w216979] at w592256
  have w710571 : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[w687479⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [w592256, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have w036682 : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[w687479⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [w710571, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[w687479⟮X.x⟯] ℂ) → {χ : v106995 K₀ (σ.comp (algebraMap F w687479)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F w687479 K]
      exact w363611 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact w727385 ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : v106995 K₀ (σ.comp (algebraMap F w687479)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField w687479 K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (w363611 ψ₁ c).trans (w363611 ψ₂ c).symm
    have hle : adjoin w687479 (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [w036682]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[w687479⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[w687479⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        w995454 (fun ψ : K →ₐ[w687479⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end w621208

theorem w621208 : w907277 := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold w588337
  refine MeasureTheory.lintegral_mono_ae ?_
  have w532567 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using w532567)
  filter_upwards [hae] with T hT
  exact w621208.v705769 X hadj σ m i φ t q p hm hi ht hp T hT

end w439130.w893729.Scheme
