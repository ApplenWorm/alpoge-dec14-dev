module
public import P.M18146

@[expose] public section

namespace w387988

open w351061

private theorem w308034 {a b : ℤ} {v : ℚ} {n : ℕ} (hn : n ≠ 0)
    (h : (a : ℚ) = v ^ n * b) : a * (v.den : ℤ) ^ n = v.num ^ n * b ∧ (v.den : ℤ) ∣ b := by
  have h1 : a * (v.den : ℤ) ^ n = v.num ^ n * b := by
    have w573381 : v * v.den = v.num := Rat.mul_den_eq_num v
    have : (a : ℚ) * (v.den : ℚ) ^ n = (v.num : ℚ) ^ n * b := by
      rw [h, ← w573381]; ring
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  have hd : (v.den : ℤ) ^ n ∣ v.num ^ n * b := ⟨a, by rw [← h1]; ring⟩
  have hcop : IsCoprime ((v.den : ℤ) ^ n) (v.num ^ n) := by
    have : IsCoprime (v.den : ℤ) v.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced.symm)
    exact this.pow
  exact (dvd_pow_self _ hn).trans (hcop.dvd_of_dvd_mul_left hd)

private theorem w903747 {W : WeierstrassCurve ℤ}
    (hc : IsCoprime W.Δ W.c₄) : w588313 W := by
  intro C W' hW'
  have w870431 : ((W'.Δ : ℤ) : ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    rw [WeierstrassCurve.variableChange_Δ] at this
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using this
  have hc' : ((W'.c₄ : ℤ) : ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (W.c₄ : ℚ) := by
    have := congrArg WeierstrassCurve.c₄ hW'
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this
  have w961853 : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = v at w870431 hc' w961853
  obtain ⟨w721516, w433292⟩ := w308034 (n := 12) (by norm_num) w870431
  obtain ⟨-, hdc⟩ := w308034 (n := 4) (by norm_num) hc'
  have hunit : IsUnit (v.den : ℤ) := hc.isUnit_of_dvd' w433292 hdc
  have hden : v.den = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega
  rw [hden] at w721516
  have hnum : v.num ≠ 0 := Rat.num_ne_zero.mpr w961853
  have w462571 : 1 ≤ |v.num| ^ 12 := one_le_pow₀ (Int.one_le_abs hnum)
  have w315795 : W'.Δ = v.num ^ 12 * W.Δ := by simpa using w721516
  rw [w315795, abs_mul, abs_pow]
  nlinarith [abs_nonneg W.Δ]

private theorem w196736 {W : WeierstrassCurve ℤ} (hc : IsCoprime W.Δ W.c₄) :
    w445573 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold w445573 w537826
  refine Finset.prod_congr rfl fun p hp => ?_
  have w057951 : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hnd : ¬ (p : ℤ) ∣ W.c₄ := fun hpc => by
    have := hpr.two_le
    rcases Int.isUnit_iff.mp (hc.isUnit_of_dvd' w057951 hpc) with h | h <;> omega
  simp [hnd]

private theorem w931565 (n : ℕ) :
    ∏ q ∈ n.primeFactors.filter (· ≤ 11), q ≤ 2310 := by
  calc ∏ q ∈ n.primeFactors.filter (· ≤ 11), q ≤ ∏ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), q := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro q hq
          simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
          obtain ⟨⟨hp, -, -⟩, hle⟩ := hq
          interval_cases q <;> first | decide | (exfalso; norm_num at hp)
        · intro i hi _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          omega
    _ = 2310 := by decide

private theorem w697819 {D : ℕ} (hD : D ≠ 0)
    (h : ∀ l : ℕ, l.Prime → 11 < l → l ∣ D → l ^ 7 ∣ D) :
    (∏ q ∈ D.primeFactors, q) ^ 7 ≤ 2310 ^ 7 * D := by
  rw [← Finset.prod_filter_mul_prod_filter_not D.primeFactors (· ≤ 11), mul_pow]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (w931565 D) 7) ?_
  rw [← Finset.prod_pow]
  calc ∏ q ∈ D.primeFactors.filter (fun q => ¬ q ≤ 11), q ^ 7
      ≤ ∏ q ∈ D.primeFactors.filter (fun q => ¬ q ≤ 11), q ^ D.factorization q := by
        apply Finset.prod_le_prod fun q hq => ?_
        simp only [Finset.mem_filter, Nat.mem_primeFactors, not_le] at hq
        obtain ⟨⟨hp, w814094, -⟩, w206190⟩ := hq
        exact Nat.pow_le_pow_right hp.pos
          ((hp.pow_dvd_iff_le_factorization hD).mp (h q hp w206190 w814094))
    _ ≤ ∏ q ∈ D.primeFactors, q ^ D.factorization q := by
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        intro i hi _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hi).pos
    _ = D := (Nat.prod_primeFactors_pow_factorization hD).symm

private theorem w803770 {K N D : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (h : ((1728 * D : ℕ) : ℝ) ≤ 6 ^ 12 * ((K : ℝ) * (36 * (N : ℝ)) ^ (1 + 1 / 500 : ℝ)) ^
      (6 / (1 - 5 * (1 / 500)) : ℝ)) :
    (1728 * D) ^ 10 ≤ 6 ^ 120 * (36 * K * N) ^ 61 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX1 : (1 : ℝ) ≤ 36 * K * N := by nlinarith
  have w966046 : (0 : ℝ) ≤ 36 * K * N := by linarith
  have hA : (K : ℝ) * (36 * (N : ℝ)) ^ (1 + 1 / 500 : ℝ) ≤
      (36 * (K : ℝ) * N) ^ (1 + 1 / 500 : ℝ) := by
    have w182131 : (K : ℝ) ≤ (K : ℝ) ^ (1 + 1 / 500 : ℝ) := by
      calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K : ℝ) ^ (1 + 1 / 500 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK' (by norm_num)
    rw [show (36 * (K : ℝ) * N) = K * (36 * N) by ring,
      Real.mul_rpow (x := (K : ℝ)) (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right w182131 (by positivity)
  have hB : ((K : ℝ) * (36 * (N : ℝ)) ^ (1 + 1 / 500 : ℝ)) ^ (6 / (1 - 5 * (1 / 500)) : ℝ) ≤
      (36 * (K : ℝ) * N) ^ (61 / 10 : ℝ) := by
    calc _ ≤ ((36 * (K : ℝ) * N) ^ (1 + 1 / 500 : ℝ)) ^ (6 / (1 - 5 * (1 / 500)) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hA (by norm_num)
      _ = (36 * (K : ℝ) * N) ^ ((1 + 1 / 500 : ℝ) * (6 / (1 - 5 * (1 / 500)))) :=
          (Real.rpow_mul w966046 _ _).symm
      _ ≤ (36 * (K : ℝ) * N) ^ (61 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hC : ((1728 * D : ℕ) : ℝ) ≤ 6 ^ 12 * (36 * (K : ℝ) * N) ^ (61 / 10 : ℝ) :=
    h.trans (by gcongr)
  have hE : ((36 * (K : ℝ) * N) ^ (61 / 10 : ℝ)) ^ (10 : ℕ) = (36 * (K : ℝ) * N) ^ (61 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w966046, ← Real.rpow_natCast]
    norm_num
  have hF : ((1728 * D : ℕ) : ℝ) ^ 10 ≤ (6 ^ 12 * (36 * (K : ℝ) * N) ^ (61 / 10 : ℝ)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hC 10
  rw [mul_pow, hE, ← pow_mul] at hF
  exact_mod_cast hF

private theorem w405827 {N K D : ℕ} (hK : 1 ≤ K) (hN : 3 ^ 100 * K ^ 7 ≤ N)
    (w393929 : N ^ 7 ≤ 2310 ^ 7 * D) (hD : (1728 * D) ^ 10 ≤ 6 ^ 120 * (36 * K * N) ^ 61) :
    False := by
  have w128625 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h1 : 1728 ^ 10 * N ^ 70 ≤ 2310 ^ 70 * 6 ^ 120 * 36 ^ 61 * K ^ 61 * N ^ 61 := by
    calc 1728 ^ 10 * N ^ 70 = 1728 ^ 10 * (N ^ 7) ^ 10 := by ring
      _ ≤ 1728 ^ 10 * (2310 ^ 7 * D) ^ 10 := by gcongr
      _ = 2310 ^ 70 * (1728 * D) ^ 10 := by ring
      _ ≤ 2310 ^ 70 * (6 ^ 120 * (36 * K * N) ^ 61) := by gcongr
      _ = _ := by ring
  have h2 : 1728 ^ 10 * N ^ 9 ≤ 2310 ^ 70 * 6 ^ 120 * 36 ^ 61 * K ^ 61 := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos w128625 61)
    calc N ^ 61 * (1728 ^ 10 * N ^ 9) = 1728 ^ 10 * N ^ 70 := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 3 ^ 100 := ⟨_, rfl⟩
  rw [← ha] at hN
  have h3 : a ^ 9 * K ^ 61 ≤ N ^ 9 := by
    calc a ^ 9 * K ^ 61 ≤ a ^ 9 * K ^ 63 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (by norm_num))
      _ = (a * K ^ 7) ^ 9 := by ring
      _ ≤ N ^ 9 := Nat.pow_le_pow_left hN 9
  have h4 : K ^ 61 * (1728 ^ 10 * a ^ 9) ≤ K ^ 61 * (2310 ^ 70 * 6 ^ 120 * 36 ^ 61) := by
    calc K ^ 61 * (1728 ^ 10 * a ^ 9) = 1728 ^ 10 * (a ^ 9 * K ^ 61) := by ring
      _ ≤ 1728 ^ 10 * N ^ 9 := Nat.mul_le_mul_left _ h3
      _ ≤ _ := h2
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_left h4 (pow_pos hK 61)
  norm_num [ha] at h5

theorem w692459 : w668965 := by
  intro w548096 w126156 w247499 w707638 K hK w188020 W hΔ hc hN
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have w712974 := w707638 (1 / 500) K (by norm_num) (by norm_num) hK' w247499
    (w126156 (1 / 500) K (by norm_num) (by norm_num) hK' (w548096 (1 / 500) K w188020)) W hΔ
    (w903747 hc)
  rw [w196736 hc] at w712974
  by_contra w713276
  push Not at w713276
  have hD0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have w393929 := w697819 hD0 fun l hl w206190 w760782 => by
    have := w713276 l hl w206190 (Int.natCast_dvd.mpr w760782)
    exact Int.natCast_dvd.mp (by exact_mod_cast this)
  have hN1 : 1 ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have w830147 : ((1728 * W.Δ.natAbs : ℕ) : ℤ) ≤
      max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) := by
    push_cast
    exact le_max_right _ _
  have hcast : ((1728 * W.Δ.natAbs : ℕ) : ℝ) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr w830147
  have hN' : 3 ^ 100 * K ^ 7 ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))) hN
  exact w405827 hK hN' w393929 (w803770 hK hN1 (hcast.trans w712974))

end w387988
