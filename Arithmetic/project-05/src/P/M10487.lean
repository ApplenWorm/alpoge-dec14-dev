import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

namespace w403962.v310521

section
open Polynomial

theorem w153104 {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [Algebra.IsIntegral B R]
    (φ : B →+* ℂ) (hk : ∀ b, algebraMap B R b = 0 → φ b = 0) :
    ∃ ψ : R →+* ℂ, ∀ b, ψ (algebraMap B R b) = φ b := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal R) fun b hb => hk b hb
  have : Q.LiesOver (RingHom.ker φ) := ⟨e.symm⟩
  let _ := (RingHom.kerLift φ).toAlgebra
  have : FaithfulSMul (B ⧸ RingHom.ker φ) (R ⧸ Q) := Ideal.Quotient.instFaithfulSMul ..
  have : Module.IsTorsionFree (B ⧸ RingHom.ker φ) (R ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.2 this
  have : Module.IsTorsionFree (B ⧸ RingHom.ker φ) ℂ := Module.isTorsionFree_iff_faithfulSMul.2
    ((faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ))
  have : Algebra.IsAlgebraic (B ⧸ RingHom.ker φ) (R ⧸ Q) :=
    @Algebra.IsIntegral.isAlgebraic _ _ _ _ _ _
      (Ideal.Quotient.algebra_isIntegral_of_liesOver Q (RingHom.ker φ))
  let ψ : (R ⧸ Q) →ₐ[B ⧸ RingHom.ker φ] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun b => ψ.commutes (Ideal.Quotient.mk _ b)⟩

section
variable {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
  [Module.Finite A R] [FaithfulSMul A R]

theorem w435017 [IsIntegrallyClosed A] (g : R) (φ : A →+* ℂ) {t : ℂ}
    (h : (minpoly A g).eval₂ φ t = 0) :
    ∃ ψ : R →+* ℂ, (∀ a, ψ (algebraMap A R a) = φ a) ∧ ψ g = t := by
  let _ : Algebra A[X] R := (aeval g : A[X] →ₐ[A] R).toRingHom.toAlgebra
  have : IsScalarTower A A[X] R := IsScalarTower.of_algHom (aeval g : A[X] →ₐ[A] R)
  have : Algebra.IsIntegral A[X] R := Algebra.IsIntegral.tower_top (R := A)
  obtain ⟨ψ, hψ⟩ := w153104 (R := R) (eval₂RingHom φ t) fun p hp => by
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral g) hp
    rw [map_mul, coe_eval₂RingHom, h, zero_mul]
  refine ⟨ψ, fun a => ?_, ?_⟩
  · have := hψ (C a)
    rwa [coe_eval₂RingHom, eval₂_C, show algebraMap A[X] R (C a) = _ from aeval_C g a] at this
  · have := hψ X
    rwa [coe_eval₂RingHom, eval₂_X, show algebraMap A[X] R X = _ from aeval_X g] at this

theorem w417443 [CharZero A] :
    ∃ h : R, ∀ x : R, ∃ (D : A) (G : A[X]), D ≠ 0 ∧
    algebraMap A R D * x = aeval h G := by
  let K := FractionRing A
  let L := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have := FractionRing.isScalarTower_liftAlgebra A L
  have : CharZero K := IsFractionRing.charZero A
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) α
  obtain ⟨c, d, d0, e⟩ := IsAlgebraic.exists_smul_eq_mul a
    (Algebra.IsAlgebraic.isAlgebraic (R := A) b) hb
  refine ⟨c, fun x => ?_⟩
  have w277002 : algebraMap R L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have d1 : algebraMap A K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 d0
  have k : algebraMap R L a / algebraMap R L b = (algebraMap A K d)⁻¹ • algebraMap R L c := by
    rw [eq_inv_smul_iff₀ d1, algebraMap_smul, ← smul_div_assoc, div_eq_iff w277002, ← map_mul, mul_comm,
      ← e, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have m : algebraMap R L x ∈ Algebra.adjoin K {algebraMap R L c} := by
    have : algebraMap R L x ∈ Algebra.adjoin K {algebraMap R L a / algebraMap R L b} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _), hα]
      trivial
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) this
    rw [k]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  obtain ⟨t, ht⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors A) K _ _ m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
  obtain ⟨G, hG⟩ := ht
  refine ⟨t, G, nonZeroDivisors.ne_zero t.2, IsFractionRing.injective R L ?_⟩
  rw [← aeval_algebraMap_apply, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  exact hG.symm

end

theorem w300513 {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CharZero A] {Q : A[X]}
    (hm : Q.Monic) (hi : Irreducible Q) :
    ∃ D : A, D ≠ 0 ∧ ∀ φ : A →+* ℂ, φ D ≠ 0 → (Q.map φ).Separable := by
  let K := FractionRing A
  have : CharZero K := IsFractionRing.charZero A
  obtain ⟨a, b, e⟩ :=
    ((hm.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hi).separable
  obtain ⟨s, hs, s1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
  obtain ⟨t, ht, t1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
  generalize IsLocalization.integerNormalization (nonZeroDivisors A) a = a' at s1
  generalize IsLocalization.integerNormalization (nonZeroDivisors A) b = b' at t1
  have k : C t * a' * Q + C s * b' * derivative Q = C (s * t) :=
    map_injective _ (IsFractionRing.injective A K) (by
      rw [derivative_map] at e
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, s1, t1, map_mul, Algebra.smul_def,
        Polynomial.algebraMap_apply]
      linear_combination C (algebraMap A K s) * C (algebraMap A K t) * e)
  refine ⟨s * t, nonZeroDivisors.ne_zero (mul_mem hs ht), fun φ h => ?_⟩
  have k' := congrArg (map φ) k
  rw [Polynomial.map_add, Polynomial.map_mul _ (q := Q), Polynomial.map_mul _ (q := derivative Q),
    map_C, ← derivative_map] at k'
  refine ⟨C (φ (s * t))⁻¹ * (C t * a').map φ, C (φ (s * t))⁻¹ * (C s * b').map φ, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, k', ← C_mul, inv_mul_cancel₀ h, C_1]

end

open MvPolynomial

def w033824 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) {s : ℕ} (y : Fin s →
    MvPolynomial ι ℂ) : Prop :=
  (∀ P : MvPolynomial (Fin s) ℂ, aeval y P ∈ I → P = 0) ∧
  (∀ g, ∃ Q : Polynomial (MvPolynomial (Fin s) ℂ), Q.Monic ∧ Irreducible Q ∧
    (∀ z, (∀ P ∈ I, eval z P = 0) → Q.eval₂ (eval fun j => eval z (y j)) (eval z g) = 0) ∧
    ∀ η t, Q.eval₂ (eval η) t = 0 → ∃ z, (∀ P ∈ I, eval z P = 0) ∧
      (fun j => eval z (y j)) = η ∧ eval z g = t) ∧
  (∃ h, ∀ x, ∃ (D : MvPolynomial (Fin s) ℂ) (G : Polynomial (MvPolynomial (Fin s) ℂ)), D ≠ 0 ∧
    ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D * eval z x =
      G.eval₂ (eval fun j => eval z (y j)) (eval z h)) ∧
  ∀ x ∉ I, ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧ ∀ z, (∀ P ∈ I, eval z P = 0) → eval z x = 0 →
    eval (fun j => eval z (y j)) D = 0

theorem w962937 {ι κ : Type} (y : κ → MvPolynomial ι ℂ) (z : ι →
    ℂ) (P : MvPolynomial κ ℂ) :
    eval z (aeval y P) = eval (fun j => eval z (y j)) P :=
  DFunLike.congr_fun (ringHom_ext (f := (eval z).comp (aeval y).toRingHom)
    (g := eval fun j => eval z (y j)) (fun c => by simp) fun i => by simp) P

theorem w722077 {ι R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (π : MvPolynomial ι ℂ →ₐ[ℂ] R) (hπ : Function.Surjective π) {s : ℕ}
    (j : MvPolynomial (Fin s) ℂ →ₐ[ℂ] R) (inj : Function.Injective j) (fin : j.Finite) :
    ∃ y : Fin s → MvPolynomial ι ℂ, w033824 (RingHom.ker π) y := by
  choose y hy using fun i => hπ (j (X i))
  have hj : ∀ P, π (aeval y P) = j P := fun P =>
    DFunLike.congr_fun (algHom_ext (f := π.comp (aeval y)) (g := j) fun i => by simpa using hy i) P
  let _ := j.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) ℂ) R := fin
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have pt : ∀ z, (∀ P ∈ RingHom.ker π, eval z P = 0) → ∃ ψ : R →+* ℂ, (∀ P, ψ (π P) = eval z P) ∧
      ψ.comp (algebraMap _ _) = eval fun j => eval z (y j) := fun z hz => by
    have k := π.toRingHom.liftOfSurjective_comp_apply hπ ⟨eval z, hz⟩
    refine ⟨_, k, RingHom.ext fun P => ?_⟩
    rw [← w962937]
    exact (congrArg _ (hj P).symm).trans (k _)
  refine ⟨y, fun P hP => inj ?_, fun g => ?_, ?_, fun x hx => ?_⟩
  · rw [← hj, map_zero]
    exact hP
  · have int := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) ℂ) (π g)
    refine ⟨_, minpoly.monic int, minpoly.irreducible int, fun z hz => ?_, fun η t h => ?_⟩
    · obtain ⟨ψ, h1, h2⟩ := pt z hz
      rw [← h2, ← h1, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    · obtain ⟨ψ, h1, h2⟩ := w435017 _ _ h
      have e : ψ.comp π.toRingHom = eval fun i => ψ (π (X i)) :=
        ringHom_ext (fun c => (congrArg ψ ((π.commutes c).trans (j.commutes c).symm)).trans
          ((h1 (C c)).trans ((eval_C c).trans (eval_C c).symm))) fun i => by simp
      have e' : ∀ P, eval (fun i => ψ (π (X i))) P = ψ (π P) :=
        fun P => (DFunLike.congr_fun e P).symm
      refine ⟨_, fun P hP => ?_, _root_.funext fun i => ?_, (e' g).trans h2⟩
      · rw [e', show π P = 0 from hP, map_zero]
      · rw [e', hy]
        exact (h1 (X i)).trans (eval_X i)
  · obtain ⟨h, hh⟩ :=
      w417443 (A := MvPolynomial (Fin s) ℂ) (R := R)
    obtain ⟨h, rfl⟩ := hπ h
    refine ⟨h, fun x => ?_⟩
    obtain ⟨D, G, w109557, e⟩ := hh (π x)
    refine ⟨D, G, w109557, fun z hz => ?_⟩
    obtain ⟨ψ, h1, h2⟩ := pt z hz
    rw [← h2, ← h1, ← h1, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, ← e, map_mul]
    rfl
  · obtain ⟨D, w109557, c, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin s) ℂ)
      (π x)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
    refine ⟨D, w109557, fun z hz h0 => ?_⟩
    obtain ⟨ψ, h1, h2⟩ := pt z hz
    rw [← h2, RingHom.comp_apply, e, map_mul, h1, h0, zero_mul]

theorem w550600 {ι : Type} [Fintype ι] (I : Ideal (MvPolynomial ι ℂ))
    [I.IsPrime] :
    ∃ (s : ℕ) (y : Fin s → MvPolynomial ι ℂ), w033824 I y := by
  obtain ⟨s, j, inj, fin⟩ := exists_finite_inj_algHom_of_fg ℂ (MvPolynomial ι ℂ ⧸ I)
  obtain ⟨y, h⟩ :=
    w722077 (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective ℂ I)
    j inj fin
  exact ⟨s, y, by rwa [show RingHom.ker (Ideal.Quotient.mkₐ ℂ I) = I from Ideal.mk_ker] at h⟩

end w403962.v310521
