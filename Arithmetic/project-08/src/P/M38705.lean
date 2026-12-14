module
public import P.M44073

namespace w387988

open w351061

private theorem w290413 (x y k : ℤ) (hk : x ^ 3 = y ^ 2 + k) :
    Int.gcd (y ^ 2) k *
        w856042 ((y ^ 2 / (Int.gcd (y ^ 2) k : ℤ)) * (k / (Int.gcd (y ^ 2) k : ℤ)) *
          (x ^ 3 / (Int.gcd (y ^ 2) k : ℤ))).natAbs ∣ (x * y * k).natAbs := by
  set g := Int.gcd (y ^ 2) k
  have hgy : (g : ℤ) ∣ y ^ 2 := Int.gcd_dvd_left _ _
  have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_right _ _
  have hgx : (g : ℤ) ∣ x ^ 3 := hk ▸ dvd_add hgy hgk
  have w469849 : g ∣ (x * y * k).natAbs := Int.natCast_dvd.mp (dvd_mul_of_dvd_right hgk _)
  apply Nat.mul_dvd_of_dvd_div w469849
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) ?_
  intro p hp
  obtain ⟨hpp, hpQ, -⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.dvd_div_iff_mul_dvd w469849]
  have w752340 : (p : ℤ) ∣ (y ^ 2 / g) * (k / g) * (x ^ 3 / g) := Int.natCast_dvd.mpr hpQ
  have hpr : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  by_cases hpx : (p : ℤ) ∣ x
  · have h1 : (g : ℤ) * p ∣ x * y * k :=
      (mul_dvd_mul hgk hpx).trans ⟨y, by ring⟩
    exact Int.natCast_dvd.mp (by exact_mod_cast h1)
  · have hpg : ¬ p ∣ g := fun h =>
      hpx (hpr.dvd_of_dvd_pow ((Int.natCast_dvd_natCast.mpr h).trans hgx))
    have w237598 : (p : ℤ) ∣ x * y * k := by
      rcases hpr.dvd_or_dvd w752340 with h | h
      · rcases hpr.dvd_or_dvd h with h | h
        · have hpy := hpr.dvd_of_dvd_pow (h.trans (Int.ediv_dvd_of_dvd hgy))
          exact (hpy.mul_left x).mul_right k
        · exact (h.trans (Int.ediv_dvd_of_dvd hgk)).mul_left _
      · exact absurd (hpr.dvd_of_dvd_pow (h.trans (Int.ediv_dvd_of_dvd hgx))) hpx
    exact ((hpp.coprime_iff_not_dvd.mpr hpg).symm).mul_dvd_of_dvd_of_dvd w469849
      (Int.natCast_dvd.mp w237598)

private theorem w598284 {ε K M a b c g R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 1 ≤ g) (hR : 0 ≤ R)
    (w773225 : a ^ 3 ≤ M) (hb2 : b ^ 2 ≤ M) (habc : M ≤ K * g * R ^ (1 + ε))
    (w939040 : g * R ≤ a * b * c) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * c ^ (1 + ε) := by
  set e := 1 + ε with he
  have he1 : 1 ≤ e := by linarith
  have he0 : 0 ≤ e := by linarith
  have w399566 : g * R ^ e ≤ (a * b * c) ^ e :=
    calc g * R ^ e ≤ g ^ e * R ^ e := by
          gcongr
          calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
            _ ≤ g ^ e := Real.rpow_le_rpow_of_exponent_le hg he1
      _ = (g * R) ^ e := (Real.mul_rpow (by linarith) hR).symm
      _ ≤ (a * b * c) ^ e := Real.rpow_le_rpow (by positivity) w939040 he0
  have ha' : a ^ e ≤ M ^ (e / 3) :=
    calc a ^ e = (a ^ ((3 : ℕ) : ℝ)) ^ (e / 3) := by
          rw [← Real.rpow_mul ha]; congr 1; push_cast; ring
      _ ≤ M ^ (e / 3) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) w773225 (by positivity)
  have hb' : b ^ e ≤ M ^ (e / 2) :=
    calc b ^ e = (b ^ ((2 : ℕ) : ℝ)) ^ (e / 2) := by
          rw [← Real.rpow_mul hb]; congr 1; push_cast; ring
      _ ≤ M ^ (e / 2) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) hb2 (by positivity)
  have key : M ≤ K * c ^ e * M ^ (5 * e / 6) :=
    calc M ≤ K * g * R ^ e := habc
      _ = K * (g * R ^ e) := by ring
      _ ≤ K * (a * b * c) ^ e := by gcongr
      _ = K * (a ^ e * b ^ e * c ^ e) := by
          rw [Real.mul_rpow (by positivity) hc, Real.mul_rpow ha hb]
      _ ≤ K * (M ^ (e / 3) * M ^ (e / 2) * c ^ e) := by gcongr
      _ = K * c ^ e * M ^ (5 * e / 6) := by
          rw [← Real.rpow_add hM, show e / 3 + e / 2 = 5 * e / 6 by ring]; ring
  calc M ^ ((1 - 5 * ε) / 6) = M ^ ((1 : ℝ) - 5 * e / 6) := by congr 1; rw [he]; ring
    _ = M / M ^ (5 * e / 6) := by rw [Real.rpow_sub hM, Real.rpow_one]
    _ ≤ K * c ^ e := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hM _)]
        exact key

public theorem w823988 : w884168 := by
  intro ε K hε w992630 hK habc x y hxy
  have w532320 : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hxy
  set k := x ^ 3 - y ^ 2 with hk
  set M : ℤ := max (max (|x| ^ 3) (y ^ 2)) |k|
  have w433931 : |k| ≤ M := le_max_right _ _
  have w578897 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs w532320
  have hMk : |(k : ℝ)| ≤ (M : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast w433931
  have w931902 : (0 : ℝ) < M := by linarith
  have hp0 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have hpe : (1 - 5 * ε) / 6 ≤ 1 + ε := by linarith
  by_cases hxy0 : x = 0 ∨ y = 0
  · have w625586 : M ≤ |k| := by
      rcases hxy0 with h | h
      · have w026327 : k = -y ^ 2 := by rw [hk, h]; ring
        refine max_le (max_le ?_ ?_)     le_rfl
        · rw [h]; simp
        · rw [w026327, abs_neg, abs_of_nonneg (sq_nonneg y)]
      · have hkx : k = x ^ 3 := by rw [hk, h]; ring
        refine max_le (max_le ?_ ?_) le_rfl
        · rw [hkx, abs_pow]
        · rw [h]; simp
    have w258644 : (M : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast w625586
    calc (M : ℝ) ^ ((1 - 5 * ε) / 6) ≤ |(k : ℝ)| ^ ((1 - 5 * ε) / 6) :=
          Real.rpow_le_rpow w931902.le w258644 hp0
      _ ≤ |(k : ℝ)| ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le w578897 hpe
      _ ≤ K * |(k : ℝ)| ^ (1 + ε) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) hK
  · obtain ⟨hx, hy⟩ := not_or.mp hxy0
    have w157207 := habc (y ^ 2) k (x ^ 3) (pow_ne_zero _ hy) w532320 (pow_ne_zero _ hx)
      (by rw [hk]; ring)
    have w157548 := w290413 x y k (by rw [hk]; ring)
    have w432643 : M ≤ max (max |y ^ 2| |k|) |x ^ 3| := by
      refine max_le (max_le ?_ ?_) ?_
      · rw [← abs_pow]; exact le_max_right _ _
      · exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
    have hpos : 0 < (x * y * k).natAbs :=
      Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hx hy) w532320)
    have w939040 := Nat.le_of_dvd hpos w157548
    have w399566 : ((Int.gcd (y ^ 2) k : ℕ) : ℝ) *
        (w856042 ((y ^ 2 / (Int.gcd (y ^ 2) k : ℤ)) * (k / (Int.gcd (y ^ 2) k : ℤ)) *
          (x ^ 3 / (Int.gcd (y ^ 2) k : ℤ))).natAbs : ℝ) ≤
        |(x : ℝ)| * |(y : ℝ)| * |(k : ℝ)| := by
      have h := (Nat.cast_le (α := ℝ)).mpr w939040
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at h
      push_cast at h
      rwa [abs_mul, abs_mul] at h
    refine w598284 hε (by linarith) w931902 (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (Nat.one_le_cast.mpr (Int.gcd_pos_of_ne_zero_right _ w532320))
      (Nat.cast_nonneg _) ?_ ?_ ((Int.cast_le.mpr w432643).trans (by exact_mod_cast w157207)) w399566
    · have h3 : |x| ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      rw [← Int.cast_abs]; exact_mod_cast h3
    · have h2 : y ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      rw [sq_abs]; exact_mod_cast h2

end w387988
