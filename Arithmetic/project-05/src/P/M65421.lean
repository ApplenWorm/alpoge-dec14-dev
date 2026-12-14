module
public import P.M16620
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open Polynomial w351061

def w158640 (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ w707597 (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def w205160 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma w752389 {x y : ℤ} (hx : w707597 x) (hy : w707597 y) : w707597 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma w622466 (m : ℕ) : 1 ≤ w856042 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma w091030 {m : ℕ} (hm : m ≠ 0) : w856042 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma w899986 (m n : ℕ) : w856042 (m * n) ≤ w856042 m * w856042 n := by
  have hm1 := w622466 m
  have hn1 := w622466 n
  have h0 : w856042 0 = 1 := by simp [w856042]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold w856042
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma w962031 {x : ℤ} (hx0 : x ≠ 0) (hx : w707597 x) : w856042 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold w856042
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma w817092 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (w808530 f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, w808530]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def w161151 : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma w984021 : w161151.natDegree = 5 := by
  rw [w161151, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma w300320 : (w161151.map (Int.castRingHom ℚ)).Separable := by
  have h : w161151.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [w161151, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma w630000 (x : ℚ) :
    (w161151.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [w161151, Finset.prod_range_succ]

private lemma w126520 (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    w808530 w161151 a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := w817092 w161151 a hr
  rw [w984021, w630000] at h
  have h' : (w808530 w161151 a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma w754165 : w161151 =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [w161151, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma w253804 (i : ℕ) : |w161151.coeff i| ≤ (50 : ℕ) := by
  rw [w754165]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma w032888 {K : ℝ}
    (w205450 : ∀ a b : ℤ, IsCoprime a b → b * w808530 w161151 a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((w161151.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (w856042 (b * w808530 w161151 a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (w734129 : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ w707597 (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ w707597 a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ w707597 (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ w707597 (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, w042049⟩ : a + 3 * r ≠ 0 ∧ w707597 (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, w182631⟩ : a + 4 * r ≠ 0 ∧ w707597 (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have w646646 : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : w707597 M :=
    w752389 (w752389 (w752389 (w752389 p0 p1) p2) w042049) w182631
  have w713276 : r * w808530 w161151 a r ≠ 0 := by
    rw [w126520 a hr]
    exact mul_ne_zero hr w646646
  have w800715 := w205450 a r w734129 w713276
  rw [w126520 a hr, w984021] at w800715
  have w384349 : w856042 (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc w856042 (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * w856042 M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((w899986 _ _).trans
            (Nat.mul_le_mul_right _ (w091030 (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * w856042 M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (w962031 w646646 hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (w856042 (r * M).natAbs : ℝ) with w726349
  have w993752 : |(r : ℝ)| ≤ H := le_max_right _ _
  have w934672 : |(a : ℝ)| ≤ H := le_max_left _ _
  have w119855 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have w152520 : 0 < H := by linarith
  have w220495 : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k w532320 w963490
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg w532320]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have w644785 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact w220495 _ (by norm_num) (by norm_num)
  have w043364 : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [w726349]; exact_mod_cast w384349
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have w354342 : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [w354342] at w800715
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w152520.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add w152520]
    norm_num
  have w221876 : 0 ≤ R := Nat.cast_nonneg _
  have w744491 : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE w800715 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left w043364 (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left w744491 (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt w152520.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem w268700 {K : ℕ → ℕ → ℕ → ℕ} (h : w793295 K) :
    w158640 (w205160 K) := by
  intro a r hr w734129 hk
  have hB := w032888 (K := (K w161151.natDegree 50 3 : ℝ))
    (fun a b hab w713276 => h w161151 w300320 50 3 w253804 a b hab w713276)
    hr w734129 hk
  rw [w984021] at hB
  have hC : ((w205160 K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [w205160]
    norm_num
  have ha : (|a| : ℝ) ≤ ((w205160 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((w205160 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem w520011 {B : ℕ} (h : w158640 B) : w920976 := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, w734129, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr w734129 hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end w387988
