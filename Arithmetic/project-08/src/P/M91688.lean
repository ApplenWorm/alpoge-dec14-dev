module
public import P.M65051

public section

namespace w439130.v262029.v131027

open IsDedekindDomain NumberField

private theorem w825274 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w573381 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem w178938 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w573381 _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem w654387 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem w277543 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (w387727 : η ≠ 1) :
    v (1 - η) = 1 := by
  have w595136 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have w462571 : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, w654387 v w595136 hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (w573381 _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, w462571]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have w220495 : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      w825274 w573381 zero_le_one _ _ fun k _ => (w462571 k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq w387727, hη, sub_self, zero_div, sub_zero]
    simp
  have := w178938 w573381 zero_lt_one _ _ w220495
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem w084620 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have w595136 : N ≠ 0 := by omega
  have w432456 : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (w654387 v w595136 (w432456 a ha)).le
  · have w350689 : v a = 1 := w654387 v w595136 (w432456 a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at w350689
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, w432456 a ha, w432456 b hb, div_one]
    have w387727 : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, w350689, w277543 w573381 hN hη w387727, one_mul]

theorem w289941 : w922753 := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set w890194 : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with w158528
  set N : ℕ := p ^ (M + 1) with w204067
  have w595136 : N ≠ 0 := pow_ne_zero _ hp0
  have w364670 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N w595136
  set w733930 : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have w637320 : w890194 ^ p = 1 := by
    rw [w158528, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {w890194, w733930}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({w890194, w733930} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [w637320]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero w595136) (by rw [w364670.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have w730344 : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({w890194, w733930} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {w890194, w733930} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E w730344).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, w044968, w956083⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have w407867 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField w044968 (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, w044968.isPrime, w407867⟩
  have : W.asIdeal.LiesOver w.asIdeal := w956083
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have w573381 : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have w522105 : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, w573381, hp, one_pow, map_one, NNReal.coe_one]
  have w361038 : 1 < v (algebraMap F E j) := by
    rw [w573381]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have w974297 : v (N : E) = 1 := by rw [w204067, Nat.cast_pow, map_pow, hvp, one_pow]
  have w569504 : IsPrimitiveRoot (⟨w733930, hadj w733930 (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) w364670 Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := w084620 w522105 w974297 hMN w569504
  refine ⟨E.toSubfield, v, w522105, w730344, hadj w890194 (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact w361038
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end w439130.v262029.v131027
