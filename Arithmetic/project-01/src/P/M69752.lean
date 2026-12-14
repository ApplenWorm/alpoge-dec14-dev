import Mathlib

set_option autoImplicit false
open TensorProduct nonZeroDivisors
namespace w675311.w680408

theorem v508129 (R S : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.Etale R S] : IsIntegrallyClosed S := by
  have le : Algebra.algebraMapSubmonoid S R⁰ ≤ S⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun e => one_ne_zero (α := S) ?_
    refine Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hr ?_
    simp only [Algebra.smul_def, e, zero_mul]
  have : IsDomain (S ⊗[R] FractionRing R) := IsLocalization.isDomain_of_le_nonZeroDivisors _ le
  have : IsDomain (FractionRing R ⊗[R] S) := (Algebra.TensorProduct.comm R (FractionRing R) S).toMulEquiv.isDomain _
  have := Algebra.FormallyUnramified.finite_of_free (FractionRing R) (FractionRing R ⊗[R] S)
  have f : IsField (S ⊗[R] FractionRing R) := MulEquiv.isField
    (isField_of_isIntegral_of_isField' (S := FractionRing R ⊗[R] S) (Field.toIsField (FractionRing R)))
    (Algebra.TensorProduct.comm R S (FractionRing R)).toMulEquiv
  have : IsFractionRing S (S ⊗[R] FractionRing R) := IsLocalization.of_le (Algebra.algebraMapSubmonoid S R⁰) _ le fun s hs => by
    obtain ⟨b, hb⟩ := f.mul_inv_cancel ((map_ne_zero_iff _ (IsLocalization.injective (S ⊗[R] FractionRing R) le)).2
      (nonZeroDivisors.ne_zero hs))
    exact IsUnit.of_mul_eq_one b hb
  refine (isIntegrallyClosed_iff (S ⊗[R] FractionRing R)).2 fun {x} hx => ?_
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := FractionRing R)).2 ⟨x, hx⟩
  obtain rfl : (toIntegralClosure R S (FractionRing R) y).1 = x := congrArg Subtype.val hy
  clear hy hx
  induction y with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, w573381⟩ := hb
    exact ⟨u + v, by rw [map_add, map_add, hu, w573381]; rfl⟩
  | tmul s a =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
    refine ⟨r • s, ?_⟩
    show (r • s) ⊗ₜ[R] (1 : FractionRing R) = s ⊗ₜ[R] a.1
    rw [smul_tmul, ← hr, Algebra.algebraMap_eq_smul_one]

theorem v666667 (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.Smooth k B] :
    IsIntegrallyClosed B := by
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k B
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  obtain ⟨t, ht, w504903⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra! z
    exact hp.ne_top (top_unique (hs.ge.trans (Ideal.span_le.2 z)))
  have le : Submonoid.powers t ≤ p.primeCompl := Submonoid.powers_le.2 w504903
  have le' := le.trans p.primeCompl_le_nonZeroDivisors
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization le'
  obtain ⟨n, g, -, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial (RingHom.isStandardSmooth_algebraMap.2 (h t ht))
  have : IsIntegrallyClosed (Localization.Away t) := by
    let _ := g.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin n) k) (Localization.Away t) := hg
    exact v508129 (MvPolynomial (Fin n) k) _
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away t) (Localization.AtPrime p) _ _ le
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away t) (Localization.AtPrime p) _ _ le
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away t) (Localization.AtPrime p) _ _ le
  exact isIntegrallyClosed_of_isLocalization _ (p.primeCompl.map (algebraMap B (Localization.Away t)))
    (map_le_nonZeroDivisors_of_injective _ (IsLocalization.injective _ le') p.primeCompl_le_nonZeroDivisors)

end w675311.w680408
