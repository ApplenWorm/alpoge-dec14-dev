module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061 UniqueFactorizationMonoid

private theorem w001194 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

private theorem w357228 {g p q : ℚ[X]} (hp : p ∈ normalizedFactors g)
    (hq : q ∈ normalizedFactors g) (hpq : p ≠ q) : IsCoprime p q := by
  have hpi := irreducible_of_normalized_factor p hp
  refine hpi.coprime_iff_not_dvd.mpr fun h => hpq ?_
  exact (hpi.associated_of_dvd (irreducible_of_normalized_factor q hq) h).eq_of_normalized
    (normalize_normalized_factor p hp) (normalize_normalized_factor q hq)

private theorem w125494 (f : ℤ[X]) (hf : 3 ≤ w837410 f) :
    ∃ A₀ B₀ : ℚ[X], f.map (Int.castRingHom ℚ) = A₀ * B₀ ∧ IsCoprime A₀ B₀ ∧ A₀.Separable ∧
      3 ≤ A₀.natDegree := by
  classical
  set g := f.map (Int.castRingHom ℚ) with hg
  have w428092 : g.map (algebraMap ℚ ℂ) = f.map (Int.castRingHom ℂ) := by
    rw [hg, Polynomial.map_map]
    congr 1
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [w837410] at hf
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr w029106
  set s := normalizedFactors g
  obtain ⟨u, hu⟩ := prod_normalizedFactors hg0
  have w728137 : s.prod = (∏ q ∈ s.toFinset with s.count q = 1, q) *
      ∏ q ∈ s.toFinset with ¬s.count q = 1, q ^ s.count q := by
    rw [Finset.prod_multiset_count, ← Finset.prod_filter_mul_prod_filter_not s.toFinset
      (fun q => s.count q = 1)]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2, pow_one]
  have hcop : ∀ p ∈ s.toFinset, ∀ q ∈ s.toFinset, p ≠ q → IsCoprime p q := fun p hp q hq hpq =>
    w357228 (Multiset.mem_toFinset.mp hp)
      (Multiset.mem_toFinset.mp hq) hpq
  have w629715 : g = (∏ q ∈ s.toFinset with s.count q = 1, q) *
      ((∏ q ∈ s.toFinset with ¬s.count q = 1, q ^ s.count q) * ↑u) := by
    rw [← hu, w728137, mul_assoc]
  refine ⟨_, _, w629715, ?_, ?_, ?_⟩
  · refine (isCoprime_mul_unit_right_right u.isUnit _ _).mpr ?_
    refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq => IsCoprime.pow_right ?_
    refine hcop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 ?_
    rintro rfl
    exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  · exact separable_prod'
      (fun p hp q hq hpq => hcop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
      fun p hp => (irreducible_of_normalized_factor p
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).separable
  · set A₀ := ∏ q ∈ s.toFinset with s.count q = 1, q
    have w671926 : A₀ ≠ 0 := left_ne_zero_of_mul (w629715 ▸ hg0)
    have hAC : A₀.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero w671926
    have hsub : {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1} ⊆
        ((A₀.map (algebraMap ℚ ℂ)).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      have hfC : f.map (Int.castRingHom ℂ) ≠ 0 := fun h => by
        rw [h, rootMultiplicity_zero] at hz
        exact zero_ne_one hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hAC, IsRoot, eval_map, ← aeval_def]
      have w432456 : aeval z g = 0 := by
        have := (rootMultiplicity_pos hfC (x := z)).mp (by rw [hz]; exact one_pos)
        rwa [IsRoot, ← w428092, eval_map, ← aeval_def] at this
      by_contra hA
      rw [w629715, map_mul, map_mul] at w432456
      have hT : aeval z (∏ q ∈ s.toFinset with ¬s.count q = 1, q ^ s.count q) = 0 := by
        rcases mul_eq_zero.mp w432456 with h | h
        · exact absurd h hA
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd h (u.isUnit.map (aeval z)).ne_zero
      rw [map_prod, Finset.prod_eq_zero_iff] at hT
      obtain ⟨q, w679150, hq⟩ := hT
      rw [map_pow] at hq
      have w190203 : aeval z q = 0 := pow_eq_zero_iff'.mp hq |>.1
      obtain ⟨hqs, w094685⟩ := Finset.mem_filter.mp w679150
      have h2 : 2 ≤ s.count q := by
        have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hqs)
        omega
      have w423175 : q ^ 2 ∣ g := by
        have := Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp h2)
        rw [Multiset.prod_replicate] at this
        exact this.trans (Dvd.intro _ hu)
      have w984751 : X - C z ∣ q.map (algebraMap ℚ ℂ) :=
        dvd_iff_isRoot.mpr (by rwa [IsRoot, eval_map, ← aeval_def])
      have hX2 : (X - C z) ^ 2 ∣ f.map (Int.castRingHom ℂ) := by
        rw [← w428092]
        exact (pow_dvd_pow_of_dvd w984751 2).trans (by
          rw [← Polynomial.map_pow]
          exact Polynomial.map_dvd _ w423175)
      have := (le_rootMultiplicity_iff hfC).mpr hX2
      omega
    calc 3 ≤ w837410 f := hf
      _ ≤ ((A₀.map (algebraMap ℚ ℂ)).roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (A₀.map (algebraMap ℚ ℂ)).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card (A₀.map (algebraMap ℚ ℂ)).roots := Multiset.toFinset_card_le _
      _ ≤ (A₀.map (algebraMap ℚ ℂ)).natDegree := card_roots' _
      _ = A₀.natDegree := natDegree_map _

theorem w291653 (f : ℤ[X]) (hf : 3 ≤ w837410 f) :
    ∃ A B : ℤ[X], A * B = f ∧ IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) ∧
      (A.map (Int.castRingHom ℚ)).Separable ∧ 3 ≤ A.natDegree := by
  obtain ⟨A₀, B₀, hfAB, hcop, hsep, w795580⟩ := w125494 f hf
  obtain ⟨P, b, hb, hP⟩ := w001194 A₀
  have hA₀ : A₀ ≠ 0 := by rintro rfl; simp at w795580
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hA₀
  set A := P.primPart
  have hcont : (P.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have w239323 : P.map (Int.castRingHom ℚ) = C (P.content : ℚ) * A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c : ℚ := (P.content : ℚ)⁻¹ * b
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have w539986 : A.map (Int.castRingHom ℚ) = C c * A₀ := by
    rw [C_mul, mul_assoc, ← hP, w239323, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hcu : IsUnit (C c) := isUnit_C.mpr hc.isUnit
  have w904270 : IsUnit (C c⁻¹) := isUnit_C.mpr (inv_ne_zero hc).isUnit
  have hfA : f.map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * (C c⁻¹ * B₀) := by
    rw [hfAB, w539986, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A f (isPrimitive_primPart P)).mpr
    (Dvd.intro _ hfA.symm)
  have w847779 : A.map (Int.castRingHom ℚ) ≠ 0 := by rw [w539986]; exact mul_ne_zero (C_ne_zero.mpr hc) hA₀
  have w536209 : B.map (Int.castRingHom ℚ) = C c⁻¹ * B₀ := by
    refine mul_left_cancel₀ w847779 ?_
    rw [← Polynomial.map_mul, ← hB, hfA]
  refine ⟨A, B, hB.symm, ?_, ?_, ?_⟩
  · rw [w539986, w536209, isCoprime_mul_unit_left_left hcu, isCoprime_mul_unit_left_right w904270]
    exact hcop
  · rw [w539986]
    exact hsep.unit_mul hcu
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hP, natDegree_C_mul (Int.cast_ne_zero.mpr hb)]
    exact w795580

end w387988
