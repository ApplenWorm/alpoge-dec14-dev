import Mathlib
import P.M44476
import P.M13901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open Polynomial IntermediateField w733392.M.w668414

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem w837771 {w927159 K : Type} [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K]
    {s : K} (hK : FiniteDimensional w927159⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w733392.G.w932045 (κ := w927159) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin w927159 {s}) y := by
  classical
  let A := Algebra.adjoin w927159 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton w927159 s⟩ : A) : w927159[X] →ₐ[w927159] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin w927159 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap w927159 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A w927159⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension w927159⟮s⟯ K
  have w010422 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← w568328]
    refine hy (v624098 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := w010422 P (algebraMap w927159 A c)
      have h2 := w010422 P (algebraMap w927159 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap w927159 K c) * P.valuation K (algebraMap w927159 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap w927159 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [w904696, w925347, this]; simp
    · rw [w568328]
      exact w010422 P ⟨s, Algebra.self_mem_adjoin_singleton w927159 s⟩
    · rw [w904696, w925347, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end w733392.X.w453161
