module

public import P.M96168
public import P.M83310

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace w790076

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w050839 {O : ValuationSubring K} {π : K} (hπ : π ∈ O) (hlt : O.valuation π < 1)
    (w713276 : π ≠ 0)
    (w762077 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    v022011 K O π := by
  refine ⟨hπ, w713276, fun x _ ↦ ⟨fun hxl ↦ ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, O.zero_mem, by rw [hx0, mul_zero]⟩
    obtain ⟨a, b, hab⟩ := w762077 x hx0
    have w528902 : O.valuation π ≠ 0 := (_root_.map_ne_zero _).2 w713276
    have w591162 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 hπ
    have hba : b < a := by
      by_contra h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [pow_add, ← mul_assoc, mul_comm (O.valuation x), mul_assoc] at hab
      have h1 : O.valuation x * O.valuation π ^ d = 1 :=
        mul_left_cancel₀ (pow_ne_zero a w528902) (hab.trans (mul_one _).symm)
      exact absurd h1 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' w591162 d)) hxl))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
    have hvx : O.valuation x = O.valuation π ^ (d + 1) := by
      rw [add_assoc, pow_add, mul_comm (O.valuation π ^ b)] at hab
      exact mul_right_cancel₀ (pow_ne_zero b w528902) hab
    refine ⟨x / π, (O.valuation_le_one_iff _).1 ?_, by field_simp⟩
    rw [map_div₀, hvx, pow_succ, mul_div_cancel_right₀ _ w528902]
    exact pow_le_one' w591162 d
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)) hlt

theorem w629478 [CharZero k] {s : K} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ K]
    {O : ValuationSubring K} (hO : w358831 k K O) (w290170 : s ∈ O) (hx : ∃ x : K, x ∉ O) :
    ∃ π : K, v022011 K O π := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({s} : Set K)
  have : IsPrincipalIdealRing A := w003775.w557687 hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := k⟮s⟯) (L := K)
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) (K := k⟮s⟯) (L := K)
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c ↦ (w003775.w809040 s c).2 c.2 O hO w290170
  let φ : C →+* O := (algebraMap C K).codRestrict O w731079
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, w538510⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply w538510
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have w539633 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact w055743
    rw [← O.valuation_le_one_iff, map_div₀, show O.valuation (algebraMap C K b) = 1 from hunit b w539633, div_one]
    exact (O.valuation_le_one_iff _).2 (w731079 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have w462571 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have w762077 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := w462571 a ha0
    obtain ⟨n, hn⟩ := w462571 b w055743
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 w055743)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have w151901 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := w462571 c hc0
  have w591162 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have w143865 : n ≠ 0 := by
    rintro rfl
    rw [hn, pow_zero] at w151901
    exact lt_irrefl _ w151901
  have w528902 : O.valuation π ≠ 0 := by
    intro h
    have w697155 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow w143865] at hn
    exact w697155 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := by
    refine lt_of_le_of_ne w591162 fun h ↦ ?_
    rw [hn, h, one_pow] at w151901
    exact lt_irrefl _ w151901
  exact ⟨π, w050839 (ψ ϖ).2 hlt (fun h ↦ w528902 (by rw [h, map_zero])) w762077⟩

end w790076

open w790076 in
theorem w230218 : w790076 := by
  intro k K _ _ _ _ t ht hfin O hO hx
  rcases O.mem_or_inv_mem t with h | h
  · exact w629478 ht hO h hx
  · have ht' : Transcendental k t⁻¹ := fun h' ↦ ht (by simpa using h'.inv)
    have heq : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
    have : FiniteDimensional k⟮t⁻¹⟯ K := by rw [heq]; exact hfin
    exact w629478 ht' hO h hx

end w439130.w843312
