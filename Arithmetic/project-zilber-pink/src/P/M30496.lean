import Mathlib
import P.M81238
import P.M39966
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Polynomial Complex ComplexConjugate NumberField

def w065969 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance w316797 (P : ℚ[X]) : IsSplittingField ℚ (w065969 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance w388240 (P : ℚ[X]) : FiniteDimensional ℚ (w065969 P) := IsSplittingField.finiteDimensional _ P

instance w797850 (P : ℚ[X]) : Normal ℚ (w065969 P) := Normal.of_isSplittingField P

instance w145099 (P : ℚ[X]) : IsGalois ℚ (w065969 P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance w868905 (P : ℚ[X]) : NumberField (w065969 P) := {}

theorem w241120 (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (w065969 P) := by
  have hle : w065969 P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ w065969 P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := w065969 P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ w065969 P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem w226177 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have w592256 : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have w674389 : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply w592256
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((w810138.F.w774639 w810138.F.w094303) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 w592256) (algebraicIndependent_unique_type_iff.2 w674389)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem w449890 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
    ∀ r ∈ (minpoly ℚ z).rootSet ℂ, conj r = r := by
  intro r hr
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hK : Countable K.toSubfield := by
    show Countable K
    exact (Module.finBasis ℚ K).equivFun.injective.countable
  have hr' : r ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_rootSet] at hr
    rw [Polynomial.mem_aroots]
    exact hr
  let ι : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ ha).symm ⟨r, hr'⟩
  obtain ⟨σ, hσ⟩ := (w810138.F.w094303 K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem w833590 : w868753 := by
  intro l _ s hs
  obtain ⟨w416359⟩ := w581521.E.w628956.w332316 (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (w416359.symm c)) = σ (w416359.symm c) := by
    intro c hc σ
    have := hs (w416359.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (w416359.symm c) := fun c hc => (w226177 (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (w416359.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have w432456 : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, w333658⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (w416359.symm c)) = 0 := by
      rw [← map_prod]; exact w333658
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact w449890 (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, w416359.symm c ∈ w065969 P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨w065969 P, inferInstance, w241120 P w432456, inferInstance,
    w416359.toRingHom.comp (algebraMap (w065969 P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨w416359.symm c, hmem c hc⟩, ?_⟩
  simp

end w581521.E7
