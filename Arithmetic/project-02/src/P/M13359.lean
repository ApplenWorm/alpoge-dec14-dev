import P.M36082
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

namespace w439130.w733592.w977071

def shift {K : Type} [Field K] [CharZero K] {k : ℕ} (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    MvPolynomial (Fin (k + 1)) ℚ →+* PowerSeries K :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp (algebraMap ℚ K))
    (Fin.cons (PowerSeries.C (algebraMap ℚ K a) + PowerSeries.X) fun i => PowerSeries.C (ψ (MvPolynomial.X i)))

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

@[simp] theorem w964357 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    shift ψ a (MvPolynomial.X 0) = PowerSeries.C (algebraMap ℚ K a) + PowerSeries.X := by
  simp [shift]

@[simp] theorem w603544 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) (i : Fin k) :
    shift ψ a (MvPolynomial.X i.succ) = PowerSeries.C (ψ (MvPolynomial.X i)) := by
  simp [shift]

@[simp] theorem w851390 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a r : ℚ) :
    shift ψ a (MvPolynomial.C r) = PowerSeries.C (algebraMap ℚ K r) := by
  simp [shift]

private def w498398 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    Polynomial (MvPolynomial (Fin k) ℚ) →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom (algebraMap ℚ K a)).toRingHom.comp (Polynomial.mapRingHom ψ))

private theorem w207436 (ψ : MvPolynomial (Fin k) ℚ →+* K)
    (hψ : Function.Injective ψ) (a : ℚ) : Function.Injective (w498398 ψ a) := by
  intro p q h
  simp only [w498398, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom] at h
  have h' := Polynomial.coe_injective K h
  exact Polynomial.map_injective ψ hψ (Polynomial.taylor_injective _ h')

private theorem w013464 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    shift ψ a = (w498398 ψ a).comp (MvPolynomial.finSuccEquiv ℚ k).toRingEquiv.toRingHom := by
  have hC : ∀ r : ℚ, ψ (MvPolynomial.C r) = algebraMap ℚ K r := fun r =>
    RingHom.congr_fun (RingHom.ext_rat (ψ.comp MvPolynomial.C) (algebraMap ℚ K)) r
  apply MvPolynomial.ringHom_ext
  · intro r
    have he : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    simp [w498398, he, hC]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [w498398, MvPolynomial.finSuccEquiv_X_zero, add_comm]
    · simp [w498398, MvPolynomial.finSuccEquiv_X_succ]

theorem w782016 (ψ : MvPolynomial (Fin k) ℚ →+* K)
    (hψ : Function.Injective ψ) (a : ℚ) : Function.Injective (shift ψ a) := by
  rw [w013464]
  exact (w207436 ψ hψ a).comp (MvPolynomial.finSuccEquiv ℚ k).injective

end w439130.w733592.w977071
