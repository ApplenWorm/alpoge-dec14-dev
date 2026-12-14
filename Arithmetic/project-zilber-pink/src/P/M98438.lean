module
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

noncomputable section

namespace w439130.w056416

theorem w918010 {A B Ω : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    (h : RingHom.ker (algebraMap A B) ≤ RingHom.ker φ) :
    ∃ ψ : B →+* Ω, ψ.comp (algebraMap A B) = φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B)
    (by rwa [Ideal.under, ← RingHom.ker_eq_comap_bot])
  change Q.comap (algebraMap A B) = RingHom.ker φ at hQp
  let p := Q.comap (algebraMap A B)
  let φ' : A ⧸ p →+* Ω := Ideal.Quotient.lift p φ fun a ha => by
    rw [← RingHom.mem_ker, ← hQp]; exact ha
  have hφ' : Function.Injective φ' := by
    refine (injective_iff_map_eq_zero φ').2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ Q.comap (algebraMap A B)
    rw [hQp, RingHom.mem_ker]
    exact hx
  let : Algebra (A ⧸ p) Ω := φ'.toAlgebra
  have hRS : Module.IsTorsionFree (A ⧸ p) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective)
  have w271975 : Module.IsTorsionFree (A ⧸ p) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hφ'
  let f : B ⧸ Q →ₐ[A ⧸ p] Ω := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap A B a) =
      algebraMap (A ⧸ p) (B ⧸ Q) (Ideal.Quotient.mk p a) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

end w439130.w056416
