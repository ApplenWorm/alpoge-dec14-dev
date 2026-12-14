import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w130888

open UniqueFactorizationMonoid

theorem w915439 {R : Type*} [CommRing R] [IsDedekindDomain R] {P I : Ideal R}
    (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

theorem v563467 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem w019670 (hloc : w611278.w467637) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (P : Ideal (𝓞 L)) (hPprime : P.IsPrime) (w407867 : P ≠ ⊥) (w945463 : P.under (𝓞 F) ∈ S)
    (hX : Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
      (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥) :
    (normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))).count P + 1 ≤
      (normalizedFactors (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)))).count P := by
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with w836095
  have w088994 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime w407867 hPprime).irreducible
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot w407867
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have w143865 : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr w143865
  have w459924 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (w915439 w459924 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [w915439 w459924 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (w915439 hPirr hY m).mpr le_rfl
  have w304552 : ¬ P ^ (m + 1) ∣ Y := by
    rw [w915439 hPirr hY]
    omega
  have hnd := hloc F L P w407867 (c + 1) m hnj hm1 w304552
  rw [w915439 hPirr w088994] at hnd
  have w477261 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, w836095, w477261]
    exact mul_dvd_mul (v563467 f hc) (v563467 f (Finset.dvd_prod_of_mem _ w945463))
  have w290392 := (w915439 hPirr hX m).mp (hm1.trans hYX)
  omega

theorem v375454 (hloc : w611278.w467637) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (T : Finset (Ideal (𝓞 L)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w)
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S) :
    differentIdeal (𝓞 F) (𝓞 L) * ∏ P ∈ T, P ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) := by
  classical
  set X : Ideal (𝓞 L) := Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
    (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) with w836095
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have w088994 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have w163522 : ∀ P ∈ T.val, Prime P := fun P hP ↦
    Ideal.prime_of_isPrime (hT P hP).2.1 (hT P hP).1
  have hPi : ∏ P ∈ T, P = T.val.prod := (Finset.prod_val T).symm
  have w578104 : ∏ P ∈ T, P ≠ 0 := by
    rw [hPi]
    exact Multiset.prod_ne_zero_of_prime _ w163522
  have w581550 : normalizedFactors (∏ P ∈ T, P) = T.val := by
    rw [hPi]
    exact normalizedFactors_prod_of_prime w163522
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero w088994 w578104) hX,
    normalizedFactors_mul w088994 w578104, w581550, Multiset.le_iff_count]
  intro P
  rw [Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L)) ∨ P ∈ T
  · obtain ⟨hPp, w407867, w945463⟩ : P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S := by
      rcases hP with hP | hP
      · have hPprime : Prime P := prime_of_normalized_factor P hP
        have w407867 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have : P.IsPrime := Ideal.isPrime_of_prime hPprime
        refine ⟨this, w407867, ?_⟩
        by_contra w945463
        have hw : P.under (𝓞 F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot w407867
        exact dvd_differentIdeal_iff.mp (dvd_of_mem_normalizedFactors hP)
          (hS _ inferInstance hw w945463 P inferInstance inferInstance)
      · exact hT P hP
    have h1 := w019670 hloc F L S P hPp w407867 w945463 hX
    rw [← w836095] at h1
    have h2 : T.val.count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup P
    omega
  · simp only [not_or] at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr (by simpa using hP.2)]
    simp

attribute [local instance] FractionRing.liftAlgebra in
theorem w336876 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem w074528 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, w336876, map_prod]

end w130888

theorem w130888 : w356923 := by
  intro hloc w903181 F L _ _ _ _ _ _ S w704948 w092302
  classical
  have w052411 : (v834982 L S).Finite := (w903181.2.2.1 F L).2.1 S w704948
  set S' : Finset (Ideal (𝓞 F)) := w704948.toFinset.image (fun w ↦ w.maximalIdeal.asIdeal)
    with hS'
  set T : Finset (Ideal (𝓞 L)) := w052411.toFinset.image (fun v ↦ v.maximalIdeal.asIdeal)
    with hT
  have hunr : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw w713276 hnot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨w, hw, w713276⟩
    have w573381 : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
    have hmem : FinitePlace.mk v ∉ S := fun h ↦
      hnot (Finset.mem_image.mpr ⟨_, w704948.mem_toFinset.mpr h, by rw [w573381]⟩)
    have := w092302 _ hmem
    rwa [w573381] at this
  have w337249 : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S' := by
    intro P hP
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, hvw⟩ := w052411.mem_toFinset.mp w573381
    refine ⟨v.maximalIdeal.isPrime, v.maximalIdeal.ne_bot, ?_⟩
    rw [hvw]
    exact Finset.mem_image.mpr ⟨w, w704948.mem_toFinset.mpr hw, rfl⟩
  have w950038 : ∀ x ∈ w704948.toFinset, ∀ y ∈ w704948.toFinset,
      (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have w276723 : ∀ x ∈ w052411.toFinset, ∀ y ∈ w052411.toFinset,
      (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hpS : w563039 S = ∑ w ∈ S', Real.log (Ideal.absNorm w) := by
    rw [w563039, finsum_mem_eq_finite_toFinset_sum _ w704948, hS', Finset.sum_image w950038]
  have w840784 : w563039 (v834982 L S) = ∑ P ∈ T, Real.log (Ideal.absNorm P) := by
    rw [w563039, finsum_mem_eq_finite_toFinset_sum _ w052411, hT, Finset.sum_image w276723]
  have w398848 : ∀ w ∈ S', (0 : ℝ) < Ideal.absNorm w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have w094430 : ∀ P ∈ T, (0 : ℝ) < Ideal.absNorm P := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hdvd := w130888.v375454 hloc F L S' T hunr w337249
  have w157548 := map_dvd Ideal.absNorm hdvd
  rw [map_mul, w130888.w074528, map_prod] at w157548
  have hn : 0 < finrank F L := finrank_pos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have w022884 : (0 : ℝ) < ∏ w ∈ S', (Ideal.absNorm w : ℝ) := Finset.prod_pos w398848
  have w434331 : (0 : ℝ) < ∏ P ∈ T, (Ideal.absNorm P : ℝ) := Finset.prod_pos w094430
  have hpos : (0 : ℝ) < (finrank F L : ℝ) ^ finrank ℚ L *
      (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L :=
    mul_pos (pow_pos hn' _) (pow_pos w022884 _)
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ∏ P ∈ T, (Ideal.absNorm P : ℝ) ≤
      (finrank F L : ℝ) ^ finrank ℚ L * (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) w157548
    exact_mod_cast this
  have key := Real.log_le_log (mul_pos hD w434331) hle
  rw [Real.log_mul hD.ne' w434331.ne', Real.log_prod (fun P hP ↦ (w094430 P hP).ne'),
    Real.log_mul (pow_pos hn' _).ne' (pow_pos w022884 _).ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun w hw ↦ (w398848 w hw).ne')] at key
  have w125541 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hDF : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have w653175 : |(NumberField.discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
        |(NumberField.discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, w125541]
    push_cast
    ring
  have w341834 : Real.log |(NumberField.discr L : ℝ)| =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) +
        finrank F L * Real.log |(NumberField.discr F : ℝ)| := by
    rw [w653175, Real.log_mul hD.ne' (pow_pos hDF _).ne', Real.log_pow]
  rw [w341834, hpS, w840784]
  linarith

end w439130.w705092.v746865
