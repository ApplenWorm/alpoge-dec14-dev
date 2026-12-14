module
public import P.M24121

@[expose] public section

namespace w387988

open w351061 Polynomial

private lemma w899986 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    w856042 (m * n) ≤ w856042 m * w856042 n := by
  unfold w856042
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

private lemma w092838 (n : ℕ) : w856042 (n ^ 2) = w856042 n := by
  unfold w856042
  rw [Nat.primeFactors_pow n two_ne_zero]

private lemma w799737 {n : ℕ} (hn : n ≠ 0) : w856042 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

private lemma w622466 (n : ℕ) : 1 ≤ w856042 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w537323 (A B : ℤ) : (X ^ 3 + C A * X + C B : ℤ[X]).natDegree = 3 := by
  compute_degree!

private lemma w860807 {A B : ℤ} {H : ℝ} (hA : |(A : ℝ)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hH : 1 ≤ H) (i : ℕ) :
    |((X ^ 3 + C A * X + C B : ℤ[X]).coeff i : ℝ)| ≤ H := by
  have hc : (X ^ 3 + C A * X + C B : ℤ[X]).coeff i =
      if i = 3 then 1 else if i = 1 then A else if i = 0 then B else 0 := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  rw [hc]
  split_ifs <;> (try simp only [Int.cast_one, Int.cast_zero, abs_one, abs_zero]) <;> linarith

private lemma w222767 (A B a d : ℤ) :
    w808530 (X ^ 3 + C A * X + C B) a d = a ^ 3 + A * a * d ^ 2 + B * d ^ 3 := by
  rw [w808530, w537323]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  norm_num
  ring

private lemma w101116 {A B : ℤ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ((X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
  have hD : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by exact_mod_cast h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Int.coe_castRingHom]
  set p : ℚ := (A : ℚ)
  set q : ℚ := (B : ℚ)
  have w197245 : derivative (X ^ 3 + C p * X + C q) = 3 * X ^ 2 + C p := by
    simp only [derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one,
      derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add, add_zero,
      add_left_inj, mul_eq_mul_right_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, X_ne_zero, or_false]
    rw [show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
    norm_num
  have key : (27 * C q - 18 * C p * X) * (X ^ 3 + C p * X + C q) +
      (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2) * (3 * X ^ 2 + C p) =
        C (4 * p ^ 3 + 27 * q ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * (27 * C q - 18 * C p * X),
    C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2), ?_⟩
  rw [w197245]
  calc _ = C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * ((27 * C q - 18 * C p * X) * (X ^ 3 + C p * X + C q) +
        (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2) * (3 * X ^ 2 + C p)) := by ring
    _ = 1 := by rw [key, ← C_mul, inv_mul_cancel₀ hD, C_1]

private lemma w707445 {a A B w d M H : ℝ}
    (hw : w ^ 2 = a ^ 3 + A * a * d ^ 2 + B * d ^ 3) (ha : |a| ≤ M) (w579870 : 0 ≤ d) (hd : d ≤ M)
    (hA : |A| ≤ H) (hB : |B| ≤ H) (hH : 1 ≤ H) :
    w ^ 2 ≤ 3 * H * M ^ 3 := by
  have w646646 : 0 ≤ M := w579870.trans hd
  have t1 : |a ^ 3| ≤ M ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 3
  have t2 : |A * a * d ^ 2| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg w579870]
    calc |A| * |a| * d ^ 2 ≤ H * M * M ^ 2 :=
          mul_le_mul (mul_le_mul hA ha (abs_nonneg _) (by linarith [abs_nonneg A]))
            (pow_le_pow_left₀ w579870 hd 2) (by positivity) (by positivity)
      _ = H * M ^ 3 := by ring
  have w823203 : |B * d ^ 3| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg w579870]
    exact mul_le_mul hB (pow_le_pow_left₀ w579870 hd 3) (by positivity) (by linarith [abs_nonneg B])
  have w748634 : M ^ 3 ≤ H * M ^ 3 := le_mul_of_one_le_left (by positivity) hH
  calc w ^ 2 = |a ^ 3 + A * a * d ^ 2 + B * d ^ 3| := by rw [← hw, abs_of_nonneg (sq_nonneg w)]
    _ ≤ |a ^ 3 + A * a * d ^ 2| + |B * d ^ 3| := abs_add_le _ _
    _ ≤ |a ^ 3| + |A * a * d ^ 2| + |B * d ^ 3| := by gcongr; exact abs_add_le _ _
    _ ≤ 3 * H * M ^ 3 := by linarith

theorem w090335 : w027256 := by
  intro E w641307 hM A B hdisc x y hy hxy
  obtain ⟨b, hb, w, hw⟩ := w641307 A B x y hxy
  have w579870 : x.den ≠ 0 := x.den_nz
  have w055743 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hb' : ((b : ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast w055743)
    exact hy ((mul_eq_zero.mp (by exact_mod_cast hw)).resolve_right hb')
  have hq : (w : ℚ) ^ 2 =
      (x.num : ℚ) ^ 3 + A * x.num * (x.den : ℚ) ^ 2 + B * (x.den : ℚ) ^ 3 := by
    have hx : x * x.den = x.num := Rat.mul_den_eq_num x
    have hd' : (x.den : ℚ) = (b : ℚ) ^ 2 := by exact_mod_cast hb
    rw [← hw, ← hx, hd']
    linear_combination ((b : ℚ) ^ 6) * hxy
  have hint : x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 = w ^ 2 := by
    exact_mod_cast hq.symm
  have hhom : w808530 (X ^ 3 + C A * X + C B) x.num x.den = w ^ 2 := by
    rw [w222767, hint]
  set H : ℝ := max (max |(A : ℝ)| |(B : ℝ)|) 2
  have w775326 : 2 ≤ H := le_max_right _ _
  have w184933 : |(A : ℝ)| ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have w689696 : |(B : ℝ)| ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have w713276 : (x.den : ℤ) * w808530 (X ^ 3 + C A * X + C B) x.num x.den ≠ 0 := by
    rw [hhom]; exact mul_ne_zero (by exact_mod_cast w579870) (pow_ne_zero 2 hw0)
  have key := hM _ (w101116 hdisc) (w537323 A B) H w775326
    (w860807 w184933 w689696 (by linarith)) x.num x.den hcop w713276
  rw [hhom] at key
  set M : ℝ := max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| with w357003
  have w944241 : (x.den : ℝ) ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp
  have hM1 : 1 ≤ M := le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w579870) w944241
  have w931902 : 0 < M := by linarith
  have w244452 : Height.logHeight₁ x = Real.log M := by
    rw [Rat.logHeight₁_eq_log_max, w357003]
    congr 1
    push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    simp
  have w083233 : ((x.den : ℤ) * w ^ 2).natAbs = x.den * w.natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have w315334 : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw0
  have w384349 : w856042 ((x.den : ℤ) * w ^ 2).natAbs ≤ w856042 x.den * w.natAbs := by
    rw [w083233]
    calc w856042 (x.den * w.natAbs ^ 2) ≤ w856042 x.den * w856042 (w.natAbs ^ 2) :=
          w899986 w579870 (pow_ne_zero 2 w315334)
      _ ≤ w856042 x.den * w.natAbs := by
          rw [w092838]; exact Nat.mul_le_mul_left _ (w799737 w315334)
  have w062432 : (w856042 ((x.den : ℤ) * w ^ 2).natAbs : ℝ) ≤ (w856042 x.den : ℝ) * |(w : ℝ)| := by
    have h := (Nat.cast_le (α := ℝ)).mpr w384349
    push_cast [Nat.cast_natAbs, Int.cast_abs] at h
    exact h
  have hR1 : (1 : ℝ) ≤ w856042 ((x.den : ℤ) * w ^ 2).natAbs := by exact_mod_cast w622466 _
  have hr1 : (1 : ℝ) ≤ w856042 x.den := by exact_mod_cast w622466 _
  have w398848 : 0 < |(w : ℝ)| := abs_pos.mpr (by exact_mod_cast hw0)
  have w976179 : (3 - 1 - 1 / 16) * Real.log M ≤
      E * Real.log H + Real.log (w856042 ((x.den : ℤ) * w ^ 2).natAbs) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos w931902 _) key
    rw [Real.log_rpow w931902, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne'
      (by linarith), Real.log_rpow (by linarith)] at h
    norm_num at h ⊢
    linarith
  have w796209 : Real.log (w856042 ((x.den : ℤ) * w ^ 2).natAbs) ≤
      Real.log (w856042 x.den) + Real.log |(w : ℝ)| := by
    rw [← Real.log_mul (by linarith) w398848.ne']
    exact Real.log_le_log (by linarith) w062432
  have w578221 : (w : ℝ) ^ 2 ≤ 3 * H * M ^ 3 := by
    have hR : (w : ℝ) ^ 2 =
        (x.num : ℝ) ^ 3 + A * x.num * (x.den : ℝ) ^ 2 + B * (x.den : ℝ) ^ 3 := by
      have h := congrArg (Int.cast : ℤ → ℝ) hint
      push_cast at h
      linarith
    exact w707445 hR (le_max_left _ _) (Nat.cast_nonneg _) w944241 w184933 w689696 (by linarith)
  have w595197 : 2 * Real.log |(w : ℝ)| ≤ Real.log 3 + Real.log H + 3 * Real.log M := by
    have h : Real.log (|(w : ℝ)| ^ 2) ≤ Real.log (3 * H * M ^ 3) :=
      Real.log_le_log (by positivity) (by rwa [sq_abs])
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h
    push_cast at h
    linarith
  have w427030 : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have w347809 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne B 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have w700731 : Real.log H ≤ w444119 A B := by
    unfold w444119
    refine Real.log_le_log (by linarith) (max_le (max_le ?_ ?_) (le_max_right _ _))
    · exact w427030.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact w347809.trans ((le_max_right _ _).trans (le_max_left _ _))
  have w927543 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have w513829 : Real.log 2 ≤ w444119 A B := by
    unfold w444119
    exact Real.log_le_log (by norm_num) (le_max_right _ _)
  have w317100 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w262360 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have w271495 : (E : ℝ) * Real.log H ≤ E * w444119 A B :=
    mul_le_mul_of_nonneg_left w700731 (Nat.cast_nonneg E)
  rw [w244452]
  nlinarith

end w387988
