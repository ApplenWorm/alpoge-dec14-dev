module
public import P.M79251

@[expose] public section

noncomputable section
namespace w387988.w430892.w493976
open MvPolynomial

theorem w298033 {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : w439130.V.v294081 K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval x p := by
  classical
  have w401847 : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let w665873 : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr w401847)
  let w464431 : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, w665873 (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, w464431 (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have w441061 : RingHom.ker w665873.rangeRestrict ≤ RingHom.ker w464431 := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : w665873 h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have w817816 := congrArg w665873 ha
    have w093696 := congrArg w464431 ha
    rw [map_mul, hh', zero_mul, hY] at w817816
    have ha0 : aeval x a = 0 := hx a w817816.symm
    rw [map_mul, map_pow, hX, hX, ha0] at w093696
    exact (mul_eq_zero.mp w093696).resolve_right (pow_ne_zero _ hq)
  let φ : w665873.range →+* F := w665873.rangeRestrict.liftOfSurjective w665873.rangeRestrict_surjective ⟨w464431, w441061⟩
  have hφ : ∀ a, φ (w665873.rangeRestrict a) = w464431 a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨w665873.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * w665873 (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ w665873.range := ⟨algebraMap _ L p, hY p⟩
    simp only [w439130.V.v294081.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : w665873.range) = w665873.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end w387988.w430892.w493976
