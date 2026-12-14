import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace w439130.w772194.w821935

open Polynomial

theorem w415709 {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsIntegral B A] (hinj : Function.Injective (algebraMap B A)) (φ : B →+* ℂ) :
    ∃ ψ : A →+* ℂ, ψ.comp (algebraMap B A) = φ := by
  classical
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal A) (by rw [Ideal.under, Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hle : Q.comap (algebraMap B A) ≤ RingHom.ker φ := hQp.le
  let φ' : B ⧸ Q.comap (algebraMap B A) →+* ℂ := Ideal.Quotient.lift _ φ (fun b hb => hle hb)
  have hφ' : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, show Q.comap (algebraMap B A) = RingHom.ker φ from hQp]
    exact hx
  let _ : Algebra (B ⧸ Q.comap (algebraMap B A)) ℂ := φ'.toAlgebra
  have : Module.IsTorsionFree (B ⧸ Q.comap (algebraMap B A)) ℂ :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hφ'
  have : Module.IsTorsionFree (B ⧸ Q.comap (algebraMap B A)) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr Ideal.algebraMap_quotient_injective
  let g := IsAlgClosed.lift (R := B ⧸ Q.comap (algebraMap B A)) (S := A ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext b
  have := g.commutes (Ideal.Quotient.mk _ b)
  simp only [RingHom.algebraMap_toAlgebra] at this
  simpa using this.trans (Ideal.Quotient.lift_mk _ φ _)

theorem w252671 {R A : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.IsIntegral R A]
    (hinj : Function.Injective (algebraMap R A)) (u : A) (φ : R →+* ℂ) (r : ℂ)
    (hr : ((minpoly R u).map φ).IsRoot r) :
    ∃ ψ : A →+* ℂ, ψ.comp (algebraMap R A) = φ ∧ ψ u = r := by
  classical
  have hu : IsIntegral R u := Algebra.IsIntegral.isIntegral u
  have : Module.IsTorsionFree R A := (Module.isTorsionFree_iff_algebraMap_injective).mpr hinj
  let e := minpoly.equivAdjoin hu
  have w432456 : (minpoly R u).eval₂ φ r = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  let χ : AdjoinRoot (minpoly R u) →+* ℂ := AdjoinRoot.lift φ r w432456
  have : Algebra.IsIntegral (Algebra.adjoin R {u}) A := Algebra.IsIntegral.tower_top R
  obtain ⟨ψ, hψ⟩ := w415709 (B := Algebra.adjoin R {u}) (A := A)
    Subtype.val_injective (χ.comp (e.symm : Algebra.adjoin R {u} →+* AdjoinRoot (minpoly R u)))
  have key : ∀ s : Algebra.adjoin R {u}, ψ s = χ (e.symm s) := fun s => RingHom.congr_fun hψ s
  refine ⟨ψ, ?_, ?_⟩
  · ext x
    have := key (algebraMap R _ x)
    simpa [χ, AdjoinRoot.lift_of] using this
  · have h1 := key (e (AdjoinRoot.root (minpoly R u)))
    have h2 : ((e (AdjoinRoot.root (minpoly R u)) : Algebra.adjoin R {u}) : A) = u :=
      AdjoinRoot.Minpoly.coe_toAdjoin_mk_X
    rw [h2, AlgEquiv.symm_apply_apply] at h1
    simpa [χ, AdjoinRoot.lift_root] using h1

end w439130.w772194.w821935
