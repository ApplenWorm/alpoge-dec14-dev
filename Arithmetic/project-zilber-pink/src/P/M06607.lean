import Mathlib
import P.M84265
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798.R
open MvPolynomial

theorem w401584 {n : ℕ} {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra (MvPolynomial (Fin n) ℂ) D]
    [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) D] [FaithfulSMul (MvPolynomial (Fin n) ℂ) D]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) D] (q : Fin (n + 1) → D) : ¬ AlgebraicIndependent ℂ q := fun h => by
  have h1 := h.cardinalMk_le_trdeg
  rw [← trdeg_add_eq ℂ (MvPolynomial (Fin n) ℂ), trdeg_eq_zero (R := MvPolynomial (Fin n) ℂ), add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le] at h1
  omega

theorem w532976 : w367924 := by
  intro m _ n P i hP hind halg
  obtain ⟨D, _, _, _, π, hs, hk⟩ : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ℂ D)
      (π : MvPolynomial m ℂ →ₐ[ℂ] D), Function.Surjective π ∧ ∀ f, π f = 0 ↔ f ∈ P :=
    ⟨MvPolynomial m ℂ ⧸ P, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℂ P,
      Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have hN : ∀ f : MvPolynomial m ℂ, π f = 0 ↔ ∀ z ∈ zeroLocus ℂ P, eval z f = 0 := fun f => by
    rw [hk]
    conv_lhs => rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    rfl
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] D := π.comp (rename i)
  letI : Algebra (MvPolynomial (Fin n) ℂ) D := φ.toRingHom.toAlgebra
  have hφ : ∀ R, algebraMap (MvPolynomial (Fin n) ℂ) D R = π (rename i R) := fun _ => rfl
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) D :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  haveI : FaithfulSMul (MvPolynomial (Fin n) ℂ) D :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun R hR =>
      hind R fun z hz => by rw [← eval_rename]; exact (hN _).1 hR z hz)
  have hX : ∀ j, IsAlgebraic (MvPolynomial (Fin n) ℂ) (π (X j)) := fun j => by
    obtain ⟨Q, hQ, h⟩ := halg j
    refine ⟨Q, hQ, ?_⟩
    have h1 := Polynomial.hom_eval₂ Q (rename i : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial m ℂ).toRingHom
      π.toRingHom (X j)
    refine h1.symm.trans ((hN _).2 fun z hz => ?_)
    have h2 : (eval z).comp (rename i : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial m ℂ).toRingHom = eval (z ∘ i) :=
      RingHom.ext fun R => eval_rename i z R
    rw [Polynomial.hom_eval₂, h2, eval_X, ← Polynomial.eval_map]
    exact h z hz
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) D := ⟨fun x => by
    obtain ⟨f, rfl⟩ := hs x
    induction f using MvPolynomial.induction_on with
    | C a =>
      have := isAlgebraic_algebraMap (A := D) (C a : MvPolynomial (Fin n) ℂ)
      rwa [hφ, rename_C] at this
    | add p q hp hq => exact map_add π p q ▸ hp.add hq
    | mul_X p j hp => exact map_mul π p _ ▸ hp.mul (hX j)⟩
  refine ⟨fun f hf => ?_, fun q => ?_⟩
  · obtain ⟨R, hR, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) ℂ) (π f)).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero fun h => hf ((hk f).1 h))
    obtain ⟨c, rfl⟩ := hs c
    rw [hφ, ← map_mul, ← sub_eq_zero, ← map_sub, hN] at hc
    refine ⟨R, hR, fun z hz h0 => ?_⟩
    have := hc z hz
    rwa [map_sub, map_mul, h0, zero_mul, sub_zero, eval_rename] at this
  · by_contra h
    refine w401584 (fun k => π (q k)) (algebraicIndependent_iff.2 fun R hR => ?_)
    by_contra h0
    refine h ⟨R, h0, (hk _).1 ?_⟩
    rw [← comp_aeval] at hR
    exact hR

end w810138.w468798.R
