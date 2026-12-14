module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial

namespace v114827

theorem w991419 (G : w260135) (n : ℕ) : (v608009 G).coeff n = derivative (G.coeff n) := by
  unfold v608009
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, derivative_zero]

theorem w799744 (a b : w260135) : v608009 (a * b) = v608009 a * b + a * v608009 b := by
  ext1 n
  simp only [w991419, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem w522243 {G H : w260135} (hG : v374654 G) (hH : H * H ∣ G) : IsUnit H := by
  obtain ⟨p, q, r, h⟩ := hG
  obtain ⟨M, rfl⟩ := hH
  refine isUnit_of_dvd_one ?_
  rw [← h, w799744, w799744, derivative_mul, derivative_mul]
  exact ⟨p * (v608009 H * M + v608009 H * M + H * v608009 M) + q * (derivative H * M + derivative H * M +
    H * derivative M) + r * H * M, by ring⟩

theorem w599089 {G : w260135} (hm : G.Monic) (hG : v374654 G) :
    Squarefree (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) := by
  intro h hh
  have h0 : h ≠ 0 := by
    rintro rfl
    exact (hm.map _).ne_zero (zero_dvd_iff.1 (by simpa using hh))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℚ[X]) h0
  set H := (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) h).primPart
  have w606593 : H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣ h := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) h
    have hu : IsUnit (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b)) :=
      isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] _)).2
        (nonZeroDivisors.ne_zero hb)))
    rw [← hu.dvd_mul_left, ← smul_eq_C_mul, algebraMap_smul, ← e,
      (IsLocalization.integerNormalization _ h).eq_C_content_mul_primPart, Polynomial.map_mul]
    exact dvd_mul_left _ _
  apply w522243 hG
  refine ((isPrimitive_primPart _).mul
    (isPrimitive_primPart _)).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℚ[X]) ?_
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul w606593 w606593).trans hh

end v114827

theorem v717013 : v114827 := by
  intro G hm hG
  have : CharZero (FractionRing ℚ[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  obtain ⟨a, b, e⟩ := PerfectField.separable_iff_squarefree.2 (v114827.w599089 hm hG)
  obtain ⟨s, hs, w986238⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) a
  obtain ⟨t, ht, w779527⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) b
  refine ⟨s * t, C t * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [derivative_map] at e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, w986238, w779527, map_mul]
  rw [← algebraMap_smul (FractionRing ℚ[X]) s a, ← algebraMap_smul (FractionRing ℚ[X]) t b,
    smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) s) *
    C (algebraMap ℚ[X] (FractionRing ℚ[X]) t)) * e

end w439130.v648205.w308999
