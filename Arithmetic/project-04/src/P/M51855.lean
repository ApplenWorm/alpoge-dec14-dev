module
public import P.M39924
public import P.M49128
public import P.M06961

@[expose] public section

namespace w387988.v622112


open Polynomial w351061 IsDedekindDomain NumberField

private lemma w200884 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    max 1 (w.valuation L x) = WithZero.exp (-min 0 (w698702 w x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  · have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    conv_lhs => rw [← WithZero.exp_log h0, ← WithZero.exp_zero]
    rw [w698702]
    rcases le_total 0 (WithZero.log (w.valuation L x)) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.2 h), min_eq_right (neg_nonpos.2 h), neg_neg]
    · rw [max_eq_left (WithZero.exp_le_exp.2 h), min_eq_left (neg_nonneg.2 h), neg_zero]

private lemma w902452 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

private lemma w755647 {K : Type*} [Field K] (c : K[X]) (x : K) (k : ℕ)
    (h : (X - C x) ^ k ∣ c) : (c /ₘ (X - C x) ^ k).eval x = (c.comp (X + C x)).coeff k := by
  have hm : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hc : c = (X - C x) ^ k * (c /ₘ (X - C x) ^ k) := by
    conv_lhs => rw [← modByMonic_add_div c ((X - C x) ^ k)]
    rw [(modByMonic_eq_zero_iff_dvd hm).2 h, zero_add]
  set q := c /ₘ (X - C x) ^ k
  rw [hc, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, eval_comp]

private lemma w439018 {L : Type} {R : Type*} [Field L] [NumberField L] [CommRing R]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (x₀ x₁ : L) (k : ℕ) :
    w.valuation L (((MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁)).coeff k) ≤
      WithZero.exp (-min 0 (w698702 w x₀)) ^ a * WithZero.exp (-min 0 (w698702 w x₁)) ^ a := by
  have w462571 : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (w698702 w x)) ^ a := fun x n hn => by
    rw [← w200884]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have w354342 : (MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁) =
      ∑ d ∈ P.support, C (θ (P.coeff d) * x₀ ^ d 0) * (X + C x₁) ^ d 1 := by
    rw [MvPolynomial.eval₂_eq', ← coe_compRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
  rw [w354342, finsetSum_coeff]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * WithZero.exp (-min 0 (w698702 w x₀)) ^ a *
        (WithZero.exp (-min 0 (w698702 w x₁)) ^ a * 1) :=
        mul_le_mul' (mul_le_mul' (w902452 w (hθ _))
          (w462571 _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀)))
          (mul_le_mul' (w462571 _ _ ((Nat.sub_le _ _).trans
            ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
            (w902452 w (isIntegral_natCast _)))
    _ = _ := by rw [one_mul, mul_one]

private lemma w550855 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x₀ x₁ z : L) (a : ℕ)
    (h : w.valuation L z ≤
      WithZero.exp (-min 0 (w698702 w x₀)) ^ a * WithZero.exp (-min 0 (w698702 w x₁)) ^ a) :
    (a : ℝ) * (min 0 (w698702 w x₀ : ℝ) + min 0 (w698702 w x₁ : ℝ)) ≤ w698702 w z := by
  set B : ℤ := a * (min 0 (w698702 w x₀) + min 0 (w698702 w x₁)) with w332491
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have key : w.valuation L z ≤ WithZero.exp (-B) := by
    refine h.trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, w332491]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have w472461 : B ≤ w698702 w z := by
    by_cases h0 : w.valuation L z = 0
    · simpa [w698702, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [w698702]
      omega
  have hcast : (a : ℝ) * (min 0 (w698702 w x₀ : ℝ) + min 0 (w698702 w x₁ : ℝ)) = (B : ℝ) := by
    rw [w332491]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast w472461

theorem w260150 {M : Type} [Field M] [NumberField M]
    (w : HeightOneSpectrum (𝓞 M)) {R' : Type*} [CommRing R'] (θ : R' →+* M)
    (hθ : ∀ x, IsIntegral ℤ (θ x)) (Q : Polynomial (MvPolynomial (Fin 2) R')) (hQ : Q.Monic)
    (A p : ℕ) (w795580 : ∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
      (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p)
    (x₀ x₁ : M) (e : ℕ) (w157548 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (w376912 θ Q x₀).coeff i)
    (y : M) (hy : (w147784 (w376912 θ Q x₀) x₁ e).IsRoot y) :
    w642484 p A w x₀ x₁ ≤ w698702 w y := by
  classical
  set S := w376912 θ Q x₀ with hS
  have w898539 : S.Monic := hQ.map _
  have w911580 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have w880344 : ∀ i, S.coeff i = MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] (Q.coeff i) :=
    fun i => by rw [hS, w376912, coeff_map]; rfl
  set D := w147784 S x₁ e with hD
  have w756918 : ∀ i ≤ Q.natDegree,
      D.coeff i = ((S.coeff i) /ₘ (X - C x₁) ^ ((Q.natDegree - i) * e)).eval x₁ := by
    intro i hi
    rw [hD, w147784, finsetSum_coeff, Finset.sum_eq_single i, coeff_C_mul_X_pow, w911580]
    · simp
    · intro j _ hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    · intro hni
      exact absurd (Finset.mem_range.2 (by omega)) hni
  have w444698 : D.natDegree = Q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hD, w147784, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl
    · rw [w756918 _ le_rfl, Nat.sub_self, zero_mul, pow_zero, divByMonic_one, ← w911580,
        w898539.coeff_natDegree, eval_one]
      exact one_ne_zero
  have w866059 : D.Monic := by
    rw [Monic, leadingCoeff, w444698, w756918 _ le_rfl, Nat.sub_self, zero_mul, pow_zero,
      divByMonic_one, ← w911580, w898539.coeff_natDegree, eval_one]
  have hsum : min 0 (w698702 w x₀ : ℝ) + min 0 (w698702 w x₁ : ℝ) ≤ 0 :=
    add_nonpos (min_le_left _ _) (min_le_left _ _)
  have hB : w642484 p A w x₀ x₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  refine w818798 w D w866059 _ hB ?_ y hy
  intro k hk
  rw [w444698] at hk ⊢
  rw [w756918 k hk.le, w755647 _ _ _ (w157548 k), w880344]
  have hle := w550855 w x₀ x₁ _ _
    (w439018 w θ hθ (Q.coeff k) _ (w795580 k).1 (w795580 k).2 x₀ x₁
      ((Q.natDegree - k) * e))
  have ha : (((Q.natDegree - k) * A / p : ℕ) : ℝ) ≤ ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := (Q.natDegree - k) * A) (n := p)
    rw [mul_div_assoc']
    exact_mod_cast this
  calc ((Q.natDegree - k : ℕ) : ℝ) * w642484 p A w x₀ x₁
      = ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) *
        (min 0 (w698702 w x₀ : ℝ) + min 0 (w698702 w x₁ : ℝ)) := by
        rw [w642484]
        ring
    _ ≤ (((Q.natDegree - k) * A / p : ℕ) : ℝ) *
        (min 0 (w698702 w x₀ : ℝ) + min 0 (w698702 w x₁ : ℝ)) :=
        mul_le_mul_of_nonpos_right ha hsum
    _ ≤ _ := hle

end w387988.v622112
