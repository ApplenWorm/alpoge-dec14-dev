module
public import P.M84578
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

theorem w925978 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1) ≤ w201609 * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun w364621 w351557 B => ?_⟩
  by_cases w370961 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.w879527 w370961
  obtain ⟨w943003, hxF⟩ := w560592 C cp ϑ A₁ a
  obtain ⟨w229205, hxL⟩ := w624152 4 ϑ w370961
  refine ⟨|w943003| + |w229205| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 W T h Y E ρ o ε U δ w119303
  have w163009 : w943003 ≤ x := by linarith [le_abs_self w943003, abs_nonneg w229205, abs_nonneg w943003]
  have w924119 : w229205 ≤ x := by linarith [le_abs_self w229205, abs_nonneg w229205, abs_nonneg w943003]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg w229205, abs_nonneg w943003]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, w910240, hn1, w492960, -, w670618, w660189, -⟩ :=
    hxF x w163009 η n m L side H0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 W
  obtain ⟨w137266, -, -⟩ := hxL x w924119
  have hx1 : 1 ≤ x := H0.w050245
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have w821773 : 1 ≤ C := H0.w524779
  have hcp : 0 < cp := H0.w426881
  have w857782 : 1 ≤ T := (one_le_pow₀ hx1).trans w119303.w487912
  have w404670 : 0 < T := by linarith
  have w351557 : (3000 : ℝ) ≤ w364621 := by exact_mod_cast w351557
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := w072787 (k := 1) (s := 1 / 2000) w119303.w487912 hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with w428303
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w154330 : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [w428303, Real.log_rpow w404670]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have w565757 : 0 ≤ Real.log T := Real.log_nonneg w857782
  have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have w724196 : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left w667311 hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left w667311 he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul w660189 hnx w143865 hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul w660189 (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := w072787 (k := 3) (s := 1 / 1000) w119303.w487912 hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have w304452 : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have w013583 : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left w154330; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := w119303.w883062
  have w177481 : 0 ≤ C * n := by positivity
  have w050874 : 0 ≤ C * r := by positivity
  have w721173 : 0 ≤ side * Real.log 2 := by positivity
  have w298783 : 0 ≤ eq' * Real.log 2 := by positivity
  have w005232 : 0 ≤ c * Real.log T := by positivity
  have w846707 : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have w258206 : (1 : ℝ) ≤ n := by
    have h := H0.w917391
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 w370961.le
    linarith
  have hε := w119303.w421817
  have w277446 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg w143865, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have w246520 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left w667311 hs0
    linarith [H0.w050013]
  have w333658 : 0 ≤ side * Real.log 2 := w721173
  have hε0 := w119303.w130531
  have w998374 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.w917391]
  have w215529 : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ w333658 hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul w277446 (mul_le_mul_of_nonneg_left w998374 w143865) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set w654877 : ℝ := E + n ^ 2 with w448513
  have w076856 := w119303.w261260
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ w258206
  have w537358 : 1 ≤ w654877 := by linarith
  have w190203 : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have w660186 : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * w654877 := by linarith
  have w096747 : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * w654877 := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * w654877) := mul_le_mul w670618 w660186 w096747 (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * w654877)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * w654877)) = P * w654877 := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * w654877 := h2.trans h3.le
  have w940487 : (n : ℝ) ^ 2 ≤ w654877 := by linarith
  have w876650 : ∀ X K : ℝ, X ≤ K * w654877 → w250094 C n X ≤ C * (K + 1) * w654877 := by
    intro X K hX
    unfold w250094
    have : X + n ^ 2 ≤ (K + 1) * w654877 := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * w654877) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * w654877 := by ring
  have hA1 := w876650 _ _ hX1
  have hA2 := w876650 _ _ hA1
  have hfin : C * (w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * w654877 := by
    have : w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * w654877 := by linarith
    calc C * (w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * w654877) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * w654877 := by ring
  have w639332 : C * (C * (C * (P + 1) + 1) + 1) ≤ w201609 := by
    rw [W.w123981]
    unfold v325187
    have w148024 : (0 : ℝ) ≤ w905775 C := Nat.cast_nonneg _
    have w234689 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ w821773 (by norm_num)
    have w221389 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ w821773 (by norm_num)
    have w726338 : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ w821773 (show 1 ≤ 4 by norm_num)
      simpa using this
    have w354342 : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have w857636 : 0 ≤ 1 / cp := by positivity
    have w807787 : 0 ≤ C ^ 4 := by positivity
    have w735125 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [w354342]
    linarith
  calc C * (w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * w654877 := hfin
    _ ≤ w201609 * w654877 := mul_le_mul_of_nonneg_right w639332 (by linarith)

end w920300.v599355.w148757.w361931
