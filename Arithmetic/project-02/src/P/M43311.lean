import P.M48107
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace w439130.v240138.w890006
open CategoryTheory AlgebraicGeometry w285463 MvPolynomial HomogeneousLocalization

variable {F : Type} [Field F]

theorem w619563 {P : Scheme.{0}} (g : Spec (.of F) ⟶ P) : IsIntegral g.image := by
  have : IrreducibleSpace g.image := by
    have h := ((IrreducibleSpace.isIrreducible_univ (Spec (.of F))).image g.toImage
      g.toImage.continuous.continuousOn).closure
    rw [Set.image_univ, g.toImage.denseRange.closure_range] at h
    exact (irreducibleSpace_def _).2 h
  have (x : g.image) : _root_.IsReduced (g.image.presheaf.stalk x) := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g.imageι x)) isOpen_univ
    have hV : IsAffineOpen (g.imageι ⁻¹ᵁ U) := IsAffineOpen.preimage hU _
    have : _root_.IsReduced Γ(g.image, g.imageι ⁻¹ᵁ U) :=
      isReduced_of_injective (g.toImage.app _).hom (g.toImage_app_injective ⟨U, hU⟩)
    have hx' : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    exact isReduced_of_injective _ (asIso (hV.fromSpec.stalkMap y)).commRingCatIsoToRingEquiv.injective
  have := isReduced_of_isReduced_stalk g.image
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem w070653 {P : Scheme.{0}} (b : P ⟶ Spec (.of ℚ)) [IsProper b] (g : Spec (.of F) ⟶ P) :
    ∃ (M : w667230 F) (c : M.X ⟶ P), IsClosedImmersion c ∧ v749107 M ≫ c = g := by
  have := w619563 g
  have h : g.toImage (IsLocalRing.closedPoint F) ⤳ genericPoint g.image := by
    rw [specializes_iff_mem_closure]
    convert g.toImage.denseRange (genericPoint g.image)
    ext x
    constructor
    · rintro rfl
      exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      exact congrArg g.toImage (Subsingleton.elim (α := PrimeSpectrum F) _ _)
  let ι := g.image.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo g.toImage
  refine ⟨⟨g.image, g.imageι ≫ b, ι.hom⟩, g.imageι, inferInstance, ?_⟩
  change (Spec.map ι ≫ g.image.fromSpecStalk _) ≫ _ = _
  rw [Spec.map_comp, Category.assoc _ _ (g.image.fromSpecStalk _), Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Scheme.Hom.toImage_imageι]

attribute [local instance] MvPolynomial.gradedAlgebra

variable [CharZero F] {ι : Type} (ρ : ι → F)

def w907526 (f : MvPolynomial ι ℚ) (h : aeval ρ f ≠ 0) : Away (homogeneousSubmodule ι ℚ) f →+* F :=
  (Localization.awayLift (aeval ρ : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom f (Ne.isUnit h)).comp
    (algebraMap _ (Localization.Away f))

theorem w327164 {f : MvPolynomial ι ℚ} (h : aeval ρ f ≠ 0) {d : ℕ} (hf : f ∈ homogeneousSubmodule ι ℚ d) (n a ha) :
    w907526 ρ f h (Away.mk _ hf n a ha) = aeval ρ a / aeval ρ f ^ n := by
  rw [w907526, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.mk_eq_mk', Localization.awayLift, IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp
  field_simp

theorem w934802 {f g x : MvPolynomial ι ℚ} (h : aeval ρ f ≠ 0) (h' : aeval ρ x ≠ 0) {d e : ℕ}
    (hf : f ∈ homogeneousSubmodule ι ℚ d) (hg : g ∈ homogeneousSubmodule ι ℚ e) (hx : x = f * g) :
    (w907526 ρ x h').comp (awayMap _ hg hx) = w907526 ρ f h := by
  ext a
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hf a
  rw [RingHom.comp_apply, awayMap_mk, w327164, w327164]
  subst hx
  rw [map_mul, mul_ne_zero_iff] at h'
  simp only [map_mul, map_pow, mul_pow]
  have := h'.2
  field_simp

theorem w587650 (j : ι) (h : aeval ρ (X j : MvPolynomial ι ℚ) ≠ 0) : (w907526 ρ (X j) h).range = v449027 ρ j := by
  have hj : (X j : MvPolynomial ι ℚ) ∈ homogeneousSubmodule ι ℚ 1 := isHomogeneous_X _ _
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hj a
    rw [w327164, aeval_def, eval₂_eq, Finset.sum_div]
    refine sum_mem fun s hs => ?_
    have hn : ∑ i ∈ s.support, s i = n := by
      have := ha (mem_support_iff.1 hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    rw [mul_div_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine mul_mem (Subring.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ => ?_)
    rw [← div_pow, aeval_X]
    exact pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) _
  · rw [v449027, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Away.mk _ hj 0 (C q) (isHomogeneous_C _ _), (w327164 ρ h hj _ _ _).trans (by simp)⟩
    · exact ⟨Away.mk _ hj 1 (X i) (isHomogeneous_X _ _), (w327164 ρ h hj _ _ _).trans (by simp)⟩

theorem w513249 [Fintype ι] : ∃ b : Proj (homogeneousSubmodule ι ℚ) ⟶ Spec (.of ℚ), IsProper b := by
  have : Algebra.FiniteType (homogeneousSubmodule ι ℚ 0) (MvPolynomial ι ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule ι ℚ 0)))) := by
    refine IsClosedImmersion.spec_of_surjective _ fun a => ?_
    obtain ⟨a, ha⟩ := a
    have hb := ha
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hb
    obtain ⟨q, rfl⟩ := hb
    exact ⟨q, rfl⟩
  exact ⟨Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule ι ℚ 0))), inferInstance⟩

theorem w539331 [Fintype ι] (h : ρ ≠ 0) :
    ∃ (M : w667230 F) (U : ι → M.X.Opens), ∀ j, ρ j ≠ 0 → M.w449565 (U j) (v449027 ρ j) := by
  obtain ⟨b, hb⟩ := w513249 (ι := ι)
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 h
  have hX (j : ι) : (X j : MvPolynomial ι ℚ) ∈ homogeneousSubmodule ι ℚ 1 := isHomogeneous_X _ _
  have e (j : ι) (h : ρ j ≠ 0) : aeval ρ (X j : MvPolynomial ι ℚ) ≠ 0 := by simpa using h
  obtain ⟨M, c, hc, hg⟩ := w070653 b (Spec.map (CommRingCat.ofHom (w907526 ρ (X j₀) (e j₀ h₀))) ≫
    Proj.awayι _ (X j₀) (hX j₀) one_pos)
  refine ⟨M, fun j => c ⁻¹ᵁ (Proj.awayι _ (X j) (hX j) one_pos).opensRange, fun j hj => ?_⟩
  rw [← w587650 ρ j (e j hj)]
  refine w439406 M c _ (CommRingCat.ofHom (w907526 ρ (X j) (e j hj))) ?_
  have hx : aeval ρ (X j * X j₀ : MvPolynomial ι ℚ) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (e j hj) (e j₀ h₀)
  rw [hg, ← w934802 ρ (e j hj) hx (hX j) (hX j₀) rfl, ← w934802 ρ (e j₀ h₀) hx (hX j₀) (hX j) (mul_comm _ _),
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end w439130.v240138.w890006
