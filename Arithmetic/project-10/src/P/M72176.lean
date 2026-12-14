module
public import P.M40494

public section

namespace w387988.w304991

open w351061

private lemma w759805 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : w160820 A B ≠ 0) :
    0 < (w884578 A B).1 ∧ 0 < (w884578 A B).2 ∧
      (w884578 A B).1.Coprime (w884578 A B).2 := by
  have hg0 : 0 < w753557 A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have w570746 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : w669077 A B * w753557 A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (w570746 ▸ Nat.gcd_dvd_left _ _))
  have w573381 : w802660 A B * w753557 A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : w386036 A B * w753557 A B = w160820 A B := by
    rw [w386036, add_mul, hu, w573381, w160820]
  have hu0 : w669077 A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have w961853 : w802660 A B ≠ 0 := left_ne_zero_of_mul (by rw [w573381]; positivity)
  have hw0 : w386036 A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (w669077 A B) (w802660 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (w669077 A B) (w753557 A B) (w802660 A B)
    rw [hu, w573381, Int.natAbs_natCast, Int.gcd_eq_natAbs, w570746, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (w386036 A B) (w669077 A B) :=
    ⟨y, x - y, by rw [w386036]; linear_combination hxy⟩
  have hvw : IsCoprime (w802660 A B) (w386036 A B) :=
    ⟨y - x, x, by rw [w386036]; linear_combination hxy⟩
  unfold w884578
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr w961853,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr w961853, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma w695641 (hPR : w322894) {K : ℕ → ℕ}
    (hH : w297733 K) {X Z : ℝ} (hX : 1 ≤ X) (w512847 : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : w706682 X Z A B) (hst : w756046 A B = s) :
    0 < (w884578 A B).1 ∧ 0 < (w884578 A B).2 ∧
      (w884578 A B).1.Coprime (w884578 A B).2 ∧
      (((w884578 A B).1 + (w884578 A B).2 : ℕ) : ℝ) ≤ w882403 K * X ^ 8 ∧
      (w856042 ((w884578 A B).1 * (w884578 A B).2 * ((w884578 A B).1 + (w884578 A B).2)) :
          ℝ) ≤
        (((w884578 A B).1 + (w884578 A B).2 : ℕ) : ℝ) *
          (w452801 * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨w418967, hA, hB, hD, hN, w523757⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := w759805 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B w418967 hA hB hD
  rw [hst] at h1
  set a := (w884578 A B).1
  set b := (w884578 A B).2
  have w702812 : ((a + b : ℕ) : ℝ) ≤ 31 * (w326043 A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (w856042 (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with w215133
  set H : ℝ := (w326043 A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [w215133]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ w452801 := by unfold w452801; norm_num
  have key : r * s ≤ w452801 * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ w452801 * w825106 A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ w452801 * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have w909351 : 0 < c / 31 := by positivity
  have w924009 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos w909351 (by linarith) (by norm_num)
  have w022138 : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add w909351]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * w452801 * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ w452801 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ w452801 * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w924009 hc.le) (by positivity)
      _ ≤ w452801 * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * w452801 * X * c ^ ((5 : ℝ) / 6) := by ring
  have w831488 : (1 : ℝ) ≤ 31 * w452801 * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * w452801 * X) ^ 8 := hH _ w831488 a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * w452801) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ w882403 K * X ^ 8 := by
          gcongr
          unfold w882403
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ w452801 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ w452801 * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) w523757 (by norm_num))
            (by positivity)
      _ = c * (w452801 * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma w815815 {K : ℕ → ℕ} (hK : w043280 K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (w856042 (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have w660390 : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with w215133
  have hc0 : 0 < c := by rw [w215133]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (w856042 (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (w856042 (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have w691230 : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (w856042 (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma w766376 (hO : w757139) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * w843416 m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have w579870 : 0 ≤ d := by positivity
  have w110546 : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w291209 : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have w911673 : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) w110546
      _ = 6 := Real.rpow_one 6
  have w462571 : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) w579870
  have w555566 : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (w843416 m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (w843416 m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * w843416 m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * w843416 m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * w843416 m * X₁ ^ (3 * d) := by rw [w555566]; ring

theorem w827495 : w649782 := by
  intro hPR hF hO K C hK hH hC n X Z hX w512847 s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := w882403 K * X ^ 8 with hX₁
  set Y : ℝ := w452801 * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ w882403 K := by
    unfold w882403; exact_mod_cast le_max_left _ _
  have w075567 : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ w882403 K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have w597482 : 0 < Y := by
    have : (0 : ℝ) < w452801 := by unfold w452801; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ w884578 q.1 q.2 with w921673
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (w856042 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact w695641 hPR hH hX w512847 hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have w041468 : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact w815815 hK _ (by linarith) w597482 ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) w075567 (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have w423081 : ∀ t ∈ T, ((S.filter fun q ↦ w884578 q.1 q.2 = t).card : ℝ) ≤
      36 * w843416 (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ w884578 q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨w418967, hA, hB, hD, -, -⟩, w082701⟩ := hS q hq.1
      exact ⟨w418967, hA, hB, hD, hq.2, w082701⟩
    calc ((S.filter fun q ↦ w884578 q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := w766376 hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * w843416 (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ w884578 q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ w884578 q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * w843416 (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum w423081
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have w782572 : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have w378989 : X₁ ^ (5 * d) ≤ w882403 K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have w638617 : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (w882403 K : ℝ) ^ (5 * d) ≤ (w882403 K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) w638617
        _ = w882403 K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (w843416 (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg w782572.le _)
  have w355873 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w041468 (Nat.cast_nonneg _))
      (Real.rpow_nonneg w782572.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * w843416 (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * w843416 (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right w355873 hF0
    _ = 36 * w843416 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add w782572, Real.rpow_add w782572]
        ring
    _ ≤ 36 * w843416 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (w882403 K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left w378989 <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) w597482.le
    _ = w549015 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold w549015
        push_cast
        ring

end w387988.w304991
