module
public import P.M24121

@[expose] public section

namespace w387988

open w351061 Real WeierstrassCurve

private theorem w536613 (A B : ℤ) : 0 < w444119 A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem w635766 {A B : ℤ} {x y : ℚ}
    (h : (w923474 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [w923474] using h1

private theorem w217869 {A B : ℤ} {P : w131508 A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem w144736 {A B : ℤ} {Q : w131508 A B} (hQ : Q ≠ 0) : w087594 Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem w045234 {A B : ℤ} (Q : w131508 A B) :
    Real.log (w087594 Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [w087594, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [w087594, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem w464154 (hQ : w101506) {A B : ℤ} (hd : w160820 A B ≠ 0)
    (P : w131508 A B) (k : ℕ) : w633609 (k • P) = (k : ℝ) ^ 2 * w633609 P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem w277900 {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (w856042 x.den) + C₂ * w444119 A B)
    {A B : ℤ} (hd : w160820 A B ≠ 0) {Q : w131508 A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (w856042 (w087594 Q)) + C₂ * w444119 A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, w923474]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (w635766 h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [w087594, Matrix.cons_val_zero]
    linarith

private theorem w471139 {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : w856042 D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (w856042 D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have w728137 : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero w728137) h
  have w062432 : 0 < w856042 D := by
    unfold w856042
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have w306385 : (0 : ℝ) < w856042 D := by exact_mod_cast w062432
  calc 2 * Real.log (w856042 D) = Real.log ((w856042 D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos w306385 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem w396387 {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem w892416 {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (w513829 : 0 < J)
    (hx : 1 ≤ x) (w277847 : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (w532320 : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc w513829).le.trans w277847
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have w019918 : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) w513829.le
  have w431138 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) w513829.le
  have w587002 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) w513829.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left w019918 w532320).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) w513829.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left w277847 hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 w513829
  have w911673 : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have w376869 : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem w513127 {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem w223525 (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(w004530 : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [w004530, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem w874858 : w800279 := by
  intro D E hH hC₁ hC₂ w348615 w079452 w634877
  obtain ⟨hc, w462519⟩ := w634877
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra w713276
  push Not at w713276
  have w157548 := w348615 A B hd P hP n hn2 w713276
  have w513829 := w536613 A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact w217869 hP (by omega)
  have hL := w277900 hC₂ hd h2n
  have w691000 : (n : ℝ) ^ 2 * w633609 P - (w004530 : ℝ) * w444119 A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [w464154 hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, w087594 ((n / l) • P) ≠ 0 := fun l hl =>
    w144736 (w217869 hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have w721042 := w471139 hnz w157548
  have w315701 : ∑ l ∈ n.primeFactors, Real.log (w087594 ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * w633609 P * (1 / (l : ℝ) ^ 2) +
        (w004530 : ℝ) * w444119 A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have w974735 := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [w464154 hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at w974735
    have w463900 := w045234 ((n / l) • P)
    have w308160 : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * w633609 P =
        (n : ℝ) ^ 2 * w633609 P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at w315701
  obtain ⟨hS, hcard⟩ := w079452 n (by omega)
  have w203073 : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (w396387 (by omega))
  have hbound := w892416 hc w513829 hx1 (w462519 A B hd hr P hP) hS w203073
    (Nat.cast_nonneg _) hL w691000 (w721042.trans w315701)
  have hle := w513127 hx1 hbound
  rw [w223525] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end w387988
