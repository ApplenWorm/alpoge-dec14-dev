module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups

private lemma w017536 {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 12) : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
  have h12 : ζ ^ 12 = 1 := hζ.pow_eq_one
  have w911673 : ζ ^ 6 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h4 : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have w458281 : ζ ^ 6 + 1 = 0 := by
    have : (ζ ^ 6 - 1) * (ζ ^ 6 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) w911673
    · exact h
  have h2 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination (ζ ^ 2 - 1) * h
  have : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination w458281
  exact (mul_eq_zero.mp this).resolve_left h2

private lemma w936123 {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ 12)
    (hgen : Algebra.adjoin K {ζ} = ⊤) :
    Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2 ≤ 12 ^ finrank ℚ L := by
  let x : 𝓞 L := ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have w858085 : algebraMap (𝓞 L) L x = ζ := rfl
  have hxq : x ^ 4 - x ^ 2 + 1 = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_add, map_sub, map_pow, map_one, map_zero, w858085]
    exact w017536 hζ
  have hx12 : x ^ 12 = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_pow, map_one, w858085]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 K) x := IsIntegralClosure.isIntegral (𝓞 K) L x
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint
    (p := (X ^ 4 - X ^ 2 + 1 : (𝓞 K)[X])) (by simp [hxq])
  set δ := aeval x (derivative (minpoly (𝓞 K) x)) with hδ
  have w728137 : δ * aeval x g = 4 * x ^ 3 - 2 * x := by
    have := congr_arg (fun p => aeval x (derivative p)) hg
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at this
    rw [← hδ] at this
    rw [← this]
    simp only [derivative_X_pow, derivative_one, map_sub, map_mul, aeval_X_pow, map_zero,
      map_natCast]
    norm_num
  have hsq : (4 * x ^ 3 - 2 * x) ^ 2 = algebraMap ℤ (𝓞 L) (-12) * x ^ 2 := by
    simp only [map_neg, map_ofNat]
    linear_combination (16 * x ^ 2) * hxq
  have w374197 : Algebra.norm ℤ x ^ 2 = 1 := by
    have h : Algebra.norm ℤ x ^ 12 = 1 := by rw [← map_pow, hx12, map_one]
    exact Int.isUnit_sq (IsUnit.of_pow_eq_one h (by norm_num))
  have w003307 : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ^ 2 = (-12) ^ finrank ℚ L := by
    rw [← map_pow, hsq, map_mul, map_pow, w374197, mul_one, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have w337308 : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ≠ 0 := by
    intro h
    rw [h] at w003307
    exact pow_ne_zero (finrank ℚ L) (by norm_num : (-12 : ℤ) ≠ 0) (by simpa using w003307.symm)
  have hmem : δ ∈ differentIdeal (𝓞 K) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 K) K L x (by rw [w858085]; exact hgen)
  have hdvd : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∣
      (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs := by
    have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
    rw [Ideal.absNorm_span_singleton] at h1
    refine h1.trans (Int.natAbs_dvd_natAbs.mpr ⟨Algebra.norm ℤ (aeval x g), ?_⟩)
    rw [← map_mul, w728137]
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr w337308) hdvd
  calc Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2
      ≤ (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 12 ^ finrank ℚ L := by
      rw [← Int.natAbs_pow, w003307, Int.natAbs_pow]
      rfl

theorem w539111 {K : Type} [Field K] [NumberField K] :
    finrank ℚ (CyclotomicField 12 K) ≤ 4 * finrank ℚ K ∧
      |(discr (CyclotomicField 12 K) : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K := by
  set L := CyclotomicField 12 K
  have hζ := IsCyclotomicExtension.zeta_spec 12 K L
  set ζ := IsCyclotomicExtension.zeta 12 K L
  have hgen : Algebra.adjoin K {ζ} = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrel : finrank K L ≤ 4 := by
    rw [(hζ.powerBasis K).finrank, hζ.powerBasis_dim K]
    have w432456 : aeval ζ (X ^ 4 - X ^ 2 + 1 : K[X]) = 0 := by
      simpa using w017536 hζ
    have w713276 : (X ^ 4 - X ^ 2 + 1 : K[X]) ≠ 0 := by
      intro h
      have := congr_arg (fun p => coeff p 0) h
      simp at this
    have w795580 : (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree = 4 := by compute_degree!
    calc (minpoly K ζ).natDegree ≤ (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd K ζ w432456) w713276
      _ = 4 := w795580
  have w396330 : finrank ℚ L ≤ 4 * finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ hrel
  refine ⟨w396330, ?_⟩
  have hD : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ≤ 144 ^ finrank ℚ K := by
    have h := w936123 (K := K) hζ hgen
    have h2 : (12 : ℕ) ^ finrank ℚ L ≤ (144 ^ finrank ℚ K) ^ 2 := by
      calc (12 : ℕ) ^ finrank ℚ L ≤ 12 ^ (4 * finrank ℚ K) :=
            Nat.pow_le_pow_right (by norm_num) w396330
        _ = (144 ^ finrank ℚ K) ^ 2 := by
          rw [pow_mul, ← pow_mul 144, mul_comm, pow_mul]
          norm_num
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp (h.trans h2)
  have hK : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have w462571 : (discr K).natAbs ^ finrank K L ≤ (discr K).natAbs ^ 4 :=
    Nat.pow_le_pow_right hK hrel
  have w083233 : (discr L).natAbs ≤ (discr K).natAbs ^ 4 * 144 ^ finrank ℚ K := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_comm]
    exact Nat.mul_le_mul w462571 hD
  have w688553 : ((discr L).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    exact_mod_cast w083233
  simpa [Nat.cast_natAbs, Int.cast_abs] using w688553

end w387988
