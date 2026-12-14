module
public import P.M26827
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace w003775

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w809040 (t x : K) :
    x ∈ w848205 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x := by
  have h := iInf_valuationSubring_superset (s := Set.range (algebraMap k K) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : x ∈ w848205 k K t ↔ x ∈ (⨅ V : {V : ValuationSubring K //
      Set.range (algebraMap k K) ∪ {t} ⊆ V.toSubring}, V.1.toSubring) := by
    simp only [Subring.mem_iInf, Subtype.forall, Set.union_subset_iff, Set.singleton_subset_iff,
      Set.range_subset_iff]
    exact ⟨fun hx V hV ↦ hx V hV.1 hV.2, fun hx V hk ht ↦ hx V ⟨hk, ht⟩⟩
  rw [key, h]
  exact Iff.rfl

theorem w557687 {t : K} (ht : Transcendental k t) :
    IsPrincipalIdealRing (Algebra.adjoin k ({t} : Set K)) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k t ht).toRingHom
    (Polynomial.algEquivOfTranscendental k t ht).surjective

theorem v805912 (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k ![t] :=
    (algebraicIndependent_iff_transcendental.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![t] = {t} := by simp
  rw [hr] at halg
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end w003775

open w003775 in
theorem w656368 : w003775 := by
  intro k K _ _ _ _ hK t ht
  have := w557687 ht
  have := v805912 hK ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable k⟮t⟯ K := inferInstance
  let A := Algebra.adjoin k ({t} : Set K)
  let C := integralClosure A K
  have : Module.Free A C := IsIntegralClosure.module_free A k⟮t⟯ K C
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮t⟯ K C
  have := IsIntegralClosure.isLocalization_of_isSeparable A k⟮t⟯ K C
  let b := (Module.Free.chooseBasis A C).reindex (Fintype.equivFin _)
  let b' := b.localizationLocalization k⟮t⟯ (nonZeroDivisors A) K
  have hb' : ∀ l, b' l = (b l : K) := fun l ↦ b.localizationLocalization_apply _ _ _ l
  refine ⟨_, fun l ↦ (b l : K), ?_, ?_, fun x ↦ ?_⟩
  · have := b'.linearIndependent
    rwa [show (b' : _ → K) = fun l ↦ (b l : K) from funext hb'] at this
  · have := b'.span_eq
    rwa [show (b' : _ → K) = fun l ↦ (b l : K) from funext hb'] at this
  · rw [w809040]
    constructor
    · intro hx
      have hsum := congrArg (fun c : C ↦ (c : K)) (b.sum_repr ⟨x, hx⟩)
      choose p hp using fun l ↦ Algebra.adjoin_mem_exists_aeval k t (b.repr ⟨x, hx⟩ l).2
      refine ⟨p, ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at hsum
      rw [← hsum]
      simp [hp]
    · rintro ⟨p, rfl⟩
      refine Subalgebra.sum_mem C fun l _ ↦ Subalgebra.mul_mem C ?_ (b l).2
      exact (integralClosure A K).algebraMap_mem ⟨aeval t (p l), aeval_mem_adjoin_singleton k t⟩

end w439130.w843312
