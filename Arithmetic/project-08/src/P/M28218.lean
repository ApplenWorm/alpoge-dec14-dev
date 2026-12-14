module
public import P.M95243

public section

namespace w439130.v262029.v131027

open Polynomial NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra

namespace w550955

theorem w790041 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) (hp : 0 < p) (ζ : 𝓞 L) (w462571 : ζ ^ p = 1)
    (hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤) :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hint : IsIntegral (𝓞 F) ζ := Algebra.IsIntegral.isIntegral ζ
  have w432456 : aeval ζ (X ^ p - 1 : (𝓞 F)[X]) = 0 := by simp [w462571]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint w432456
  have w197245 := congrArg (fun q => aeval ζ (derivative q)) hg
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at w197245
  have hmem : aeval ζ (derivative (minpoly (𝓞 F) ζ)) * aeval ζ g ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F) F L ζ hadj)
  rw [← w197245] at hmem
  have hp1 : ζ ^ (p - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp, w462571]
  have := Ideal.mul_mem_right ζ _ hmem
  simpa [mul_assoc, hp1] using this

end w550955

theorem w322775 : w550955 := by
  intro F L _ _ _ _ _ p hp hcyc v w hwv w573381
  have hpos : 0 < p := hp.out.pos
  have : NeZero p := ⟨hpos.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  let ζ : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hpos⟩
  have w462571 : ζ ^ p = 1 := by
    ext
    simp only [map_pow, map_one]
    exact hζ.pow_eq_one
  have hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hmem := w550955.w790041 p hpos ζ w462571 hadj
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    by_contra w092302
    have hdvd := (dvd_differentIdeal_iff (P := w.asIdeal)).mpr w092302
    have hw : algebraMap (𝓞 F) (𝓞 L) (p : 𝓞 F) ∈ w.asIdeal := by
      rw [map_natCast]
      exact Ideal.dvd_iff_le.mp hdvd hmem
    have hv' : (p : 𝓞 F) ∈ v.asIdeal := by
      rw [← hwv]
      exact hw
    have hlt := (v.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).mpr hv'
    simp [w573381] at hlt
  exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F)

end w439130.v262029.v131027
