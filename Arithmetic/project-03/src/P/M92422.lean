import P.M06805

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w557687 {φ : K} (hφ : Transcendental k φ) :
    IsPrincipalIdealRing (Algebra.adjoin k {φ}) :=
  .of_surjective _ (Polynomial.algEquivOfTranscendental k φ hφ).surjective

theorem w206747 [PerfectField k] (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (p e : ℕ) [ExpChar k p] [ExpChar A p] : (iterateFrobenius A p e).Finite := by
  refine RingHom.IsIntegral.to_finite (fun x => ⟨Polynomial.X ^ p ^ e - Polynomial.C x,
    Polynomial.monic_X_pow_sub_C _ (expChar_pow_pos A p e).ne', by simp [iterateFrobenius_def]⟩)
    (.of_comp_finiteType (f := algebraMap k A) ?_)
  rw [← RingHom.iterateFrobenius_comm]
  exact (RingHom.finiteType_algebraMap.2 ‹_›).comp (.of_surjective _ (bijective_iterateFrobenius k p e).2)

theorem w073614 {A R S : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] [CommRing S] [Algebra A R]
    (G : R →+* S) (hG : Function.Injective G) (h : (G.comp (algebraMap A R)).Finite) : Module.Finite A R := by
  let := (G.comp (algebraMap A R)).toAlgebra
  have : Module.Finite A S := h
  exact .of_injective (AlgHom.mk G fun _ => rfl : R →ₐ[A] S).toLinearMap hG

theorem w597200 (A F K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] [Field F] [Algebra A F] [IsFractionRing A F] [Field K] [Algebra F K] [Algebra A K]
    [IsScalarTower A F K] [FiniteDimensional F K] (p : ℕ) [ExpChar A p] (h : ∀ e, (iterateFrobenius A p e).Finite) :
    Module.Finite A (integralClosure A K) := by
  let L := separableClosure F K
  have : ExpChar F p := expChar_of_injective_algebraMap (IsFractionRing.injective A F) p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap F L).injective p
  have : IsScalarTower A L K := .of_algebraMap_eq fun _ => rfl
  let G := IsPurelyInseparable.iterateFrobenius L K p le_rfl
  have hG := IsPurelyInseparable.algebraMap_iterateFrobenius L (L := K) p le_rfl
  refine w073614 ((G.comp (algebraMap _ K)).codRestrict (integralClosure A L) fun x =>
    (isIntegral_algebraMap_iff (B := K)).1 (by rw [RingHom.comp_apply, hG]; exact x.2.pow _))
    (fun x y e => Subtype.ext (G.injective (congrArg Subtype.val e))) ?_
  convert (RingHom.finite_algebraMap.2 (IsIntegralClosure.finite A F L (integralClosure A L))).comp
    (h (IsPurelyInseparable.exponent L K)) using 1
  ext a
  refine (hG (algebraMap A K a)).trans ?_
  rw [← map_pow, IsScalarTower.algebraMap_apply A L K]
  rfl

open scoped algebraAdjoinAdjoin in
theorem w364130 [PerfectField k] {φ : K} (hφ : Transcendental k φ) [FiniteDimensional k⟮φ⟯ K] :
    Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) := by
  have := w557687 hφ
  obtain ⟨p, _⟩ := ExpChar.exists k
  have : ExpChar (Algebra.adjoin k {φ}) p := expChar_of_injective_algebraMap (algebraMap k _).injective p
  have := Algebra.FiniteType.adjoin_of_finite (R := k) (Set.finite_singleton φ)
  exact w597200 _ k⟮φ⟯ K p fun e => w206747 (k := k) _ p e

end w439130.w705092.Field
