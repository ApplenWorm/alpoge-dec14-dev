module
public import P.M73354
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

namespace w439130.V.v992012

open w351061 MvPolynomial KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K : Type*} [Field K] [CharZero K] {ι : Type*}

noncomputable def w149770 {s : ι → K} (hs : AlgebraicIndependent ℚ s) (j : ι) :
    Derivation ℚ (Algebra.adjoin ℚ (Set.range s)) K :=
  Derivation.mk' ((aeval s).toLinearMap ∘ₗ (pderiv j).toLinearMap ∘ₗ hs.aevalEquiv.symm.toLinearMap) <| by
    intro a b
    have key : ∀ c, aeval s (hs.aevalEquiv.symm c) = (c : K) := fun c => by
      rw [← hs.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]; rfl
    change aeval s (pderiv j (hs.aevalEquiv.symm (a * b))) =
      a • aeval s (pderiv j (hs.aevalEquiv.symm b)) + b • aeval s (pderiv j (hs.aevalEquiv.symm a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, key, key,
      Algebra.smul_def, Algebra.smul_def]
    rfl

theorem w584060 [DecidableEq ι] {s : ι → K} (hs : AlgebraicIndependent ℚ s) (i j : ι) :
    w149770 hs j ⟨s i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = if i = j then 1 else 0 := by
  have hX : (⟨s i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin ℚ (Set.range s)) =
      hs.aevalEquiv (X i) := Subtype.ext (by
        change s i = algebraMap _ K (hs.aevalEquiv (X i))
        rw [hs.algebraMap_aevalEquiv, aeval_X])
  rw [hX]
  change aeval s (pderiv j (hs.aevalEquiv.symm (hs.aevalEquiv (X i)))) = _
  rw [AlgEquiv.symm_apply_apply, pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem w987320 [Algebra.EssFiniteType ℚ K] [Fintype ι] {s : ι → K}
    (hs : AlgebraicIndependent ℚ s) : LinearIndependent K fun i => D ℚ K (s i) := by
  classical
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range s))
      (IntermediateField.adjoin ℚ (Set.range s)) := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.EssFiniteType (IntermediateField.adjoin ℚ (Set.range s)) K := .of_comp ℚ _ K
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range s)) K :=
    .comp _ (IntermediateField.adjoin ℚ (Set.range s)) K
  have hinj : Function.Injective (mapBaseChange ℚ (Algebra.adjoin ℚ (Set.range s)) K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℚ _ K x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ∑ i, c i ⊗ₜ[Algebra.adjoin ℚ (Set.range s)]
      D ℚ _ (⟨s i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin ℚ (Set.range s)) = 0 := by
    apply hinj
    rw [map_sum, map_zero, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapBaseChange_tmul, map_D]
    rfl
  have h1 := congrArg (LinearMap.liftBaseChange K (w149770 hs j).liftKaehlerDifferential) h0
  simpa [LinearMap.liftBaseChange_tmul, w584060, Pi.single_apply] using h1

theorem w926235 [Algebra.EssFiniteType ℚ K] [Module.Finite K (Derivation ℚ K K)]
    [Fintype ι] {s : ι → K} (hs : AlgebraicIndependent ℚ s) :
    Fintype.card ι ≤ Module.finrank K (Derivation ℚ K K) := by
  classical
  have w573381 := w987320 hs
  have hf : ∀ j, ∃ f : Ω[K⁄ℚ] →ₗ[K] K, ∀ i, f (D ℚ K (s i)) = if i = j then 1 else 0 := by
    intro j
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply j) ∘ₗ w573381.repr)
    refine ⟨g, fun i => ?_⟩
    have h := LinearMap.congr_fun hg ⟨D ℚ K (s i), Submodule.subset_span (Set.mem_range_self i)⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h, LinearMap.comp_apply, w573381.repr_eq_single i _ rfl, Finsupp.lapply_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  choose f hf using hf
  apply LinearIndependent.fintype_card_le_finrank (b := fun j => linearMapEquivDerivation ℚ K (f j))
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ K K => d (s j)) hc
  simp only [Derivation.coe_zero, Pi.zero_apply] at h
  have hd : ∀ i, linearMapEquivDerivation ℚ K (f i) (s j) = f i (D ℚ K (s j)) := fun i => rfl
  have hsum : (∑ i, c i • linearMapEquivDerivation ℚ K (f i)) (s j) =
      ∑ i, (c i • linearMapEquivDerivation ℚ K (f i)) (s j) := by
    change Derivation.coeFnAddMonoidHom (∑ i, c i • linearMapEquivDerivation ℚ K (f i)) (s j) = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [← h, hsum, Finset.sum_eq_single j]
  · rw [Derivation.smul_apply, hd, hf]
    simp
  · intro i _ hij
    rw [Derivation.smul_apply, hd, hf]
    simp [Ne.symm hij]
  · simp

theorem w545723 : w765406 := by
  classical
  intro P r hr
  have : Algebra.EssFiniteType ℚ P.K := by
    rw [← IntermediateField.fg_top_iff, ← P.w501751]
    exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have : Module.Finite P.K (Derivation ℚ P.K P.K) := .of_basis P.w107538
  constructor
  intro a
  by_contra ha
  have ht : Transcendental (Algebra.adjoin ℚ (Set.range r)) a := fun halg =>
    ha (halg.extendScalars (FaithfulSMul.algebraMap_injective _ _))
  have h := w926235 ((hr.option_iff_transcendental a).mpr ht)
  rw [Module.finrank_eq_card_basis P.w107538] at h
  simp at h

end w439130.V.v992012
