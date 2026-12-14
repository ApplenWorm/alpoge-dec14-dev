module
public import P.M40494

public section

namespace w387988.w304991

open w351061 Finset

private theorem w759805 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : w160820 A B ≠ 0) :
    0 < (w884578 A B).1 ∧ 0 < (w884578 A B).2 ∧
      (w884578 A B).1.Coprime (w884578 A B).2 := by
  have w453817 : 0 < w753557 A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((w753557 A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have w573381 : ((w753557 A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : w669077 A B * w753557 A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : w802660 A B * w753557 A B = 27 * B ^ 2 := Int.ediv_mul_cancel w573381
  have hw' : w386036 A B * w753557 A B = w160820 A B := by
    rw [w386036, add_mul, hu', hv', w160820]
  have hu0 : w669077 A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have w961853 : w802660 A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : w386036 A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (w669077 A B).natAbs = 4 * A.natAbs ^ 3 / w753557 A B := by
    refine (Nat.div_eq_of_eq_mul_left w453817 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (w802660 A B).natAbs = 27 * B.natAbs ^ 2 / w753557 A B := by
    refine (Nat.div_eq_of_eq_mul_left w453817 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (w669077 A B) (w802660 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd w453817
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (w386036 A B) (w669077 A B) :=
    ⟨y, x - y, by rw [w386036]; linear_combination hxy⟩
  have hvw : IsCoprime (w802660 A B) (w386036 A B) :=
    ⟨y - x, x, by rw [w386036]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold w884578
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr w961853, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr w961853, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem w622466 (m : ℕ) : 1 ≤ w856042 m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem w757320 (A B : ℤ) : 1 ≤ w756046 A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem w594666 {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (w702812 : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have w152520 : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have w833170 : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) w152520.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have w723362 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add w152520]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, w723362]; ring

private theorem w956934 (hPR : w322894) {K : ℕ → ℕ} (hK : w297733 K)
    {X Z : ℝ} (hX : 1 ≤ X) (w512847 : 1 ≤ Z) {A B : ℤ} (h : w706682 X Z A B) :
    (w756046 A B : ℝ) ≤ w452801 * w882403 K * X ^ 9 := by
  obtain ⟨w418967, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := w759805 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B w418967 hA hB hD
  set a := (w884578 A B).1
  set b := (w884578 A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with w215133
  set R : ℝ := (w452801 : ℝ)
  have hR : 1 ≤ R := by simp [R, w452801]
  have w119855 : 1 ≤ (w326043 A B : ℝ) := w512847.trans hH
  have hr : 1 ≤ (w856042 (a * b * (a + b)) : ℝ) := by exact_mod_cast w622466 _
  have hs : 1 ≤ (w756046 A B : ℝ) := by exact_mod_cast w757320 A B
  have hc : 0 < c := by rw [w215133]; exact_mod_cast Nat.add_pos_left ha b
  have w702812 : c ≤ 31 * w326043 A B := by rw [w215133]; exact_mod_cast h2
  have w462571 : 0 ≤ (w326043 A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (w856042 (a * b * (a + b)) : ℝ) * w756046 A B ≤
      R * X * (c * (w326043 A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have w062432 : (w856042 (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (w856042 (a * b * (a + b)) : ℝ) ≤ (w856042 (a * b * (a + b)) : ℝ) * w756046 A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (w326043 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (w594666 hc w119855 w702812) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have w562137 : c ≤ w882403 K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab w062432
      _ = ((K 34 ^ 7 * (31 * w452801) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ w882403 K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (w756046 A B : ℝ) ≤ (w856042 (a * b * (a + b)) : ℝ) * w756046 A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (w326043 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (w882403 K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos w119855 (by norm_num)
    _ = R * w882403 K * X ^ 9 := by ring

private theorem w965533 {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with w657258
  have hε : 0 < ε := by positivity
  have w966046 : 0 < X := one_pos.trans_le hX
  have w985261 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have w769764 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have w017495 : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg w769764
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have w463900 : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have w345303 : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div w966046.le hε
    rwa [w657258, div_div_eq_mul_div, div_one, mul_comm, ← w657258] at h
  have w011886 : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left w985261 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem w131060 : w584200 := by
  intro hPR K C hK hT n X Z hX w512847 S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with w657258
  set P : ℝ := (w452801 : ℝ) * w882403 K with w481624
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (w549015 K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with w921673
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [w452801]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have w966046 : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ w756046 q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨w757320 _ _, Nat.le_floor (w956934 hPR hK hX w512847 (hS q hq))⟩
  have w423081 (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ w756046 q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX w512847 s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have w404670 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg w966046.le _))
    (Real.rpow_nonneg (zero_le_one.trans w512847) _)
  have w354342 : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add w966046, w657258]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ w756046 q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum w423081
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) w404670
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (w965533 hP hX n) w404670
    _ = w816018 K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [w354342, w816018, w921673, w481624]; push_cast; ring

end w387988.w304991
