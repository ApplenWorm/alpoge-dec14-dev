module
public import P.M87506
public import P.M66551
public import P.M33970
public import P.M96375
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

open TensorProduct

namespace w729997

universe w

private theorem w009545 (A Ω : Type*) [CommRing A] [IsDomain A] [Field Ω]
    [Algebra A Ω] [FaithfulSMul A Ω] : Module.Flat A Ω := by
  let _ := FractionRing.liftAlgebra A Ω
  exact Module.Flat.trans A (FractionRing A) Ω

private theorem w676533 (A R Ω : Type*) [CommRing A]
    [CharZero A] [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have w571670 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  have := w009545 A Ω
  obtain ⟨n, F, ψ, g, hF, hg, hψ, w994228⟩ := w353895 A R
  have : IsDomain (Ω ⊗[A] AdjoinRoot F) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) ψ.toLinearMap hψ).isDomain
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ψ)
  have hg' : ψ (AdjoinRoot.of F g) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    rw [map_eq_zero_iff ψ hψ] at h0
    obtain ⟨b, hb, w098653⟩ := w420068 Ω F hF hg
    refine (w098653 Ω ((map_ne_zero_iff _ w571670).2 hb)).2 ?_
    rw [h0, TensorProduct.tmul_zero]
  obtain ⟨a₂, ha₂, h₂⟩ := w420068 Ω F hF hg
  obtain ⟨a₃, ha₃, h₃⟩ := w481076 (A := A) hg'
  refine ⟨a₂ * a₃, mul_ne_zero ha₂ ha₃, fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  obtain ⟨hD, h0⟩ := h₂ k (left_ne_zero_of_mul hk)
  exact w026850 ψ hψ _ w994228 h0 (h₃ k (right_ne_zero_of_mul hk).isUnit)

theorem w460690 (A R Ω : Type*) [CommRing A] [CharZero A] [CommRing R]
    [Algebra A R] [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    [FaithfulSMul A Ω] [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have w571670 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  obtain ⟨a₁, ha₁, w947021⟩ := w745466 A R
  let R' := Localization.Away (algebraMap A R a₁)
  have : Algebra.FiniteType A R' :=
    .trans (S := R) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap A R a₁)) R')
  have w976298 := w306460 (k := Ω) (R := R) (R' := R') a₁
    ((map_ne_zero_iff _ w571670).2 ha₁).isUnit
  have : IsDomain (Ω ⊗[A] R') :=
    (AlgEquiv.ofBijective _ w976298).symm.injective.isDomain (AlgEquiv.ofBijective _ w976298).symm
  have hR' : Function.Injective
      (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R') :=
    Algebra.TensorProduct.includeRight_injective w571670
  have : IsDomain R' := hR'.isDomain _
  have : FaithfulSMul A R' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h : Function.Injective (algebraMap A (Ω ⊗[A] R')) := by
      rw [IsScalarTower.algebraMap_eq A Ω (Ω ⊗[A] R'), RingHom.coe_comp]
      exact (algebraMap Ω (Ω ⊗[A] R')).injective.comp w571670
    rw [← (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R').comp_algebraMap,
      RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨a', ha', h'⟩ := w676533 A R' Ω
  refine ⟨a₁ * a', mul_ne_zero ha₁ ha', fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  have := h' k (right_ne_zero_of_mul hk)
  exact (w306460 (k := k) (R := R) (R' := R') a₁
    (left_ne_zero_of_mul hk).isUnit).injective.isDomain _

end w729997
