module
public import P.M05035
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial

theorem w954359 (s : ℕ) : Function.Injective (algebraMap (w222586 s) (w658516 s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (w222586 s) (w658516 s) z : w658516 s) : w384117 s) =
      algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (w222586 s) (w932981 s) ((algebraMap (w932981 s) (w384117 s)).injective h')

theorem w492564 {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end w439130.w966260.w930355

open w439130.w966260.w930355 MvPolynomial in
theorem w439130.w966260.w930355.w557204 : w439130.w966260.w930355.w997316 := by
  intro s t
  classical
  let f : w222586 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (w222586 s) (w658516 s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := w658516 s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (w222586 s) (w658516 s) a ∈ (⊥ : Ideal (w658516 s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (w222586 s) (w658516 s))] at ha
      rw [w954359 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (w222586 s) (w658516 s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (w658516 s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) (w658516 s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (w222586 s) (w658516 s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) (w658516 s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, w221290⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      w221290, map_zero]⟩
  haveI : Module.IsTorsionFree (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) (w658516 s ⧸ Q) :=
    w492564 Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) (w658516 s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (w222586 s) (w658516 s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (w222586 s) (w658516 s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) ℂ :=
    w492564 (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (w658516 s ⧸ Q) →ₐ[w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (w222586 s) (w658516 s) (X i)) =
      algebraMap (w222586 s ⧸ Q.comap (algebraMap (w222586 s) (w658516 s))) (w658516 s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (w222586 s) (w658516 s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
