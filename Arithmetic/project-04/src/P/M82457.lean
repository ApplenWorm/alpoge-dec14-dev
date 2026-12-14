import P.M92971
import P.M89610
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace w756626.K

theorem w411789 {L K A : Type} [Field L] [Field K] [Algebra L K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra L A] [Algebra.FiniteType L A] (x : ℕ → K) (hx : AlgebraicIndependent L x) :
    ∃ φ : A →ₐ[L] K, Function.Injective φ := by
  obtain ⟨s, g, hg, hf⟩ := exists_finite_inj_algHom_of_fg L A
  have hy : Function.Injective (aeval (R := L) fun i : Fin s => x i) := hx.comp _ Fin.val_injective
  letI : Algebra (MvPolynomial (Fin s) L) A := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin s) L) K := (aeval (R := L) fun i : Fin s => x i).toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) L) A := hf
  have : FaithfulSMul (MvPolynomial (Fin s) L) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : FaithfulSMul (MvPolynomial (Fin s) L) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hy
  let ψ : A →ₐ[MvPolynomial (Fin s) L] K := IsAlgClosed.lift
  have h1 : ∀ b, ψ (g b) = aeval (R := L) (fun i : Fin s => x i) b := fun b => ψ.commutes b
  refine ⟨⟨ψ.toRingHom, fun c => ?_⟩, ?_⟩
  · have h := h1 (algebraMap L _ c)
    rw [AlgHom.commutes, AlgHom.commutes] at h
    exact h
  · show Function.Injective ψ.toRingHom
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := MvPolynomial (Fin s) L) ?_
    rw [eq_bot_iff]
    intro b hb
    have h : ψ (g b) = 0 := hb
    rw [h1] at h
    exact hy (h.trans (map_zero _).symm)

theorem w649646 {L K σ : Type} [Field L] [Field K] [Algebra L K] [IsAlgClosed K] [Finite σ] (x : ℕ → K)
    (hx : AlgebraicIndependent L x) (p : Ideal (MvPolynomial σ L)) (hp : p.IsPrime) :
    ∃ z : σ → K, ∀ P, aeval z P = 0 ↔ P ∈ p := by
  obtain ⟨φ, hφ⟩ := w411789 (A := MvPolynomial σ L ⧸ p) x hx
  refine ⟨fun i => φ (Ideal.Quotient.mkₐ L p (X i)), fun P => ?_⟩
  have e : aeval (fun i => φ (Ideal.Quotient.mkₐ L p (X i))) = φ.comp (Ideal.Quotient.mkₐ L p) :=
    algHom_ext fun i => by rw [aeval_X]; rfl
  rw [e, AlgHom.comp_apply, map_eq_zero_iff _ hφ]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem w463343 (Ω : Type) [Field Ω] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra Ω K) (y : ℝ → K),
    AlgebraicIndependent Ω y := by
  refine ⟨AlgebraicClosure (FractionRing (MvPolynomial ℝ Ω)), inferInstance, inferInstance, inferInstance, _,
    ((algebraicIndependent_X ℝ Ω).map' (f := IsScalarTower.toAlgHom Ω _ (FractionRing (MvPolynomial ℝ Ω)))
      (IsFractionRing.injective _ _)).map' (f := IsScalarTower.toAlgHom Ω _ _) (RingHom.injective _)⟩

theorem w154650 : w710439 := by
  intro k Ω _ _ _
  obtain ⟨K, _, _, _, y, hy⟩ := w463343 Ω
  letI : Algebra k K := ((algebraMap Ω K).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω K := IsScalarTower.of_algebraMap_eq' rfl
  have hx : AlgebraicIndependent Ω fun n : ℕ => y n := hy.comp _ Nat.cast_injective
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hy.injective.uncountable,
    fun σ _ => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · obtain ⟨z, hz⟩ := w649646 _ (hx.restrictScalars (algebraMap k Ω).injective) p hp
    exact ⟨z, Ideal.ext hz⟩
  · obtain ⟨z, hz⟩ := w649646 _ hx p hp
    exact ⟨z, Ideal.ext hz⟩

end w756626.K
