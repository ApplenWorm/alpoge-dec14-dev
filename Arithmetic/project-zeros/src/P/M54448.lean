module
public import P.M84578
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

namespace w024122

theorem v537254 (h T M x N' N'' P Q m e e2 w590009 w916073 w268332 w079641 : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (w036682 : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (w236722 : w268332 ≤ h) (hN' : N' ≤ M) (w681756 : 0 ≤ N')
    (w862039 : N'' ≤ M) (w332960 : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (w307765 : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (w441559 : e2 ≤ x) (w904120 : 0 ≤ e2)
    (hl : 0 ≤ w079641) (w239942 : w079641 ≤ 1) (w722820 : w590009 ≤ 5 * x ^ 5) (w594193 : w916073 ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * w079641) + h * P * w590009 + w268332) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * w079641) + h * Q * w916073 ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * w079641) + h * Q * w916073 + w268332)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have w512396 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have w249435 : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have w856884 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := w856884.trans w036682
  have w947401 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have w474806 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have w240610 : 0 ≤ h * M := mul_nonneg hh M0
  have w292120 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one w249435)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := w036682
  have w547309 : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one w249435)
  have w382148 : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left w292120 hh
  have w226245 : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have w414016 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * w079641 ≤ x := (mul_le_of_le_one_right he0 w239942).trans he
  have w951127 : 0 ≤ e * w079641 := mul_nonneg he0 hl
  have w519254 : e2 * w079641 ≤ x := (mul_le_of_le_one_right w904120 w239942).trans w441559
  have w707248 : 0 ≤ e2 * w079641 := mul_nonneg w904120 hl
  have w596787 : m * (e * w079641) ≤ x * x := mul_le_mul hm el w951127 x0
  have w404609 : m * (e2 * w079641) ≤ x * x := mul_le_mul hm w519254 w707248 x0
  have w674330 : h * P * m * (e * w079641) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * w079641) = (h * P) * (m * (e * w079641)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) w596787 (mul_nonneg hm0 w951127) w240610
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left w947401 w240610
      _ = h * (M * x ^ 6) := by ring
  have w399631 : h * P * w590009 ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * w590009 ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left w722820 (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) w240610
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have w514551 : w268332 ≤ h * (M * x ^ 6) := w236722.trans (le_mul_of_one_le_right hh w512396)
  have hI : h * P * m * (e * w079641) + h * P * w590009 + w268332 ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one w512396); linarith
  have w630743 : h * Q * m * (e2 * w079641) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * w079641) = (h * Q) * (m * (e2 * w079641)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) w404609 (mul_nonneg  hm0 w707248) w240610
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left w947401 w240610
      _ = h * (M * x ^ 6) := by ring
  have w367541 : h * Q * w916073 ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * w916073 ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left w594193 (mul_nonneg hh w307765)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * w079641) + h * P * w590009 + w268332) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI w681756
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have w513829 : 10 * (h * Q * m * (e2 * w079641) + h * Q * w916073 + w268332) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * w079641) + h * Q * w916073 + w268332)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left w513829 w332960
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right w862039 (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end w024122

theorem w519377 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * w250094 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * w250094 C n (w250094 C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * w250094 C n (w250094 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := w560592 C cp ϑ A₁ a
  refine ⟨max c ⌈2 * w656684 C A₁ a + 7⌉₊, ?_⟩
  intro w364621 w351557 B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, w472762, -, -, -, w445833, w719764, w655064, w466591, w812891, w910240, w390955, -, -, w670618, w660189, w374572⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      w700772 w938284 w172159 w750103 hw
  have w420780 : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) w420780
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have w819175 : (0 : ℝ) ≤ C := le_trans zero_le_one h0.w524779
  have hp0 : 0 ≤ w656684 C A₁ a := by
    unfold w656684 v799560
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (w219224 C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) w819175) h1) h3
    linarith [h0.w042738]
  have hM1 : 1 ≤ x ^ w656684 C A₁ a := Real.one_le_rpow x1 hp0
  have w857782 : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.w487912
  have w236722 : T ^ c ≤ h := (pow_le_pow_right₀ w857782 (le_of_max_le_left w351557)).trans hW.w712866
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one w857782) c) w236722
  have w036682 : (x ^ w656684 C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * w656684 C A₁ a + 7) = (x ^ w656684 C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * w656684 C A₁ a + 7 = w656684 C A₁ a + w656684 C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * w656684 C A₁ a + 7) ≤ x ^ ((⌈2 * w656684 C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have w033666 : x ^ ⌈2 * w656684 C A₁ a + 7⌉₊ ≤ x ^ w364621 := pow_le_pow_right₀ x1 (le_of_max_le_right w351557)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (w033666.trans hW.w487912)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.w917391
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have w978027 : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.w206267
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have w549954 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.w780560]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have w308160 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w239942 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.w130531
  have w316566 : ε ≤ 1 := hW.w421817.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have w461860 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have w050874 : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left w670618 w819175
        _ = 4 * C / cp := by ring
        _ ≤ x := w374572
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul w316566 hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have w721173 : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) w239942).trans w910240
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) w308160) w721173 2
    have w823203 : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have w748634 : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.w435526.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have w206909 : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have w055743 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.w261260; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul w050874 hb w055743 x0.le
      _ = 4 * x ^ 4 := by ring
  have w876650 : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → w250094 C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ w512847
    unfold w250094
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) w819175
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right w660189 (add_nonneg w512847 (sq_nonneg x))
  have w722820 : w250094 C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := w876650 _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have w594193 : w250094 C n (w250094 C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := w876650 _ _ w722820 (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ w656684 C A₁ a := by
    have := w812891.trans w472762; push_cast at this; exact this
  have w663260 : (1 : ℝ) ≤ N' := by exact_mod_cast w445833
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ w656684 C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 w663260
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ w656684 C A₁ a := hPN
  exact w024122.v537254 h T (x ^ w656684 C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) w420780 hM1 w036682 hh
    w236722 (w655064.trans w472762) (Nat.cast_nonneg _) w466591 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) w978027
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) w549954 (Nat.cast_nonneg _) w308160 w239942 w722820 w594193

end w920300.v599355.w148757.w361931

