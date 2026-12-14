module
public import P.M84578
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w100454

open w920300.v599355.w148757.w361931

theorem w250943 {x T s k : ℝ} {w364621 : ℕ} (hT : x ^ w364621 ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ w364621 * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have w404670 : 0 < T := lt_of_lt_of_le (pow_pos hx0 w364621) hT
  rw [Real.rpow_neg w404670.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (w072787 hT hx hs hk)

theorem w839971 {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem w353855 {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end w920300.v599355.w148757.w100454

namespace w920300.v599355.w148757.w361931

open w920300.v599355.w148757.w100454

set_option maxHeartbeats 800000 in
theorem w379976 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (w094317 C A r N₀ κ w938284 T o ε ≤ 1 / 4) ∧
      (w094317 C A r N₀ κ w938284 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (w459056 C A r N₀ κ w938284 T o ε ≤ 1) ∧
      (10 * w459056 C A r N₀ κ w938284 T o ε + w579128 T ≤ w201609 * ε + x ^ (-(A₁ / 3))) ∧
      (10 * w750049 C A r N₀ κ w938284 T o δ + w579128 T ≤ w201609 * δ + x ^ (-(A₁ / 3))) ∧
      (C * w507534 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + w579128 T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|w656684 C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro w364621 w351557 B
  by_cases w370961 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.w879527 w370961⟩
  obtain ⟨w778506, w173356⟩ := w560592 C cp ϑ A₁ a
  obtain ⟨w801358, w804597⟩ := w624152 (8 * C ^ 2) ϑ w370961
  refine ⟨max (max w778506 w801358) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 w
    T hh Y E ρ o ε U δ hw
  have hxa : w778506 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : w801358 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨w601481, w019246, w049581, w682507, w310289, w880604, -, -, -, -, w946369, -, -, -, hnx, w492960, -, -, -, -⟩ :=
    w173356 x hxa η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 w
  obtain ⟨w137266, w913212, -⟩ := w804597 x hxb
  have hC : 1 ≤ C := h0.w524779
  have w819175 : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.w042738
  have hx1 : 1 ≤ x := h0.w050245
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg w819175] at hxc
  have w012405 : C ≤ C ^ 2 := by nlinarith [mul_nonneg w819175 (sub_nonneg.2 hC)]
  have w999404 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have w013491 : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg w819175 3) (sub_nonneg.2 hC)]
  have w055186 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have w630840 : 0 ≤ C ^ 2 := sq_nonneg C
  have w932776 : 0 ≤ C ^ 3 := pow_nonneg w819175 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have w350689 : 0 ≤ v799560 a := by unfold v799560; have := le_max_right a 4; linarith
  have w745873 : 0 ≤ w656684 C A₁ a := by
    unfold w656684
    have : 0 ≤ 200 * C * v799560 a * (w219224 C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w819175) w350689) (by positivity)
    linarith
  have w872095 : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|w656684 C A₁ a| + |A₁| + 6) ≤ w364621 :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast w351557)
  rw [abs_of_nonneg w745873, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at w872095
  have hT : x ^ w364621 ≤ T := hw.w487912
  have w404670 : 0 < T := lt_of_lt_of_le (pow_pos hx0 w364621) hT
  have hε0 : 0 ≤ ε := hw.w130531
  have w522544 : 0 ≤ δ := hw.w832733
  have w116903 : 0 ≤ o := hw.w690389
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have w190203 : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have w307765 : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have w146387 : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      w353855 hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w720522 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      w353855 hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have w501123 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right w501123 w190203]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC w190203]
  have w400209 : w579128 T ≤ q := by
    rw [hq]; unfold w579128
    exact w250943 hT hx1 (by norm_num) (by norm_num; linarith)
  have w087074 : 0 ≤ w579128 T := by unfold w579128; exact (Real.rpow_pos_of_pos w404670 _).le
  have ho : o ≤ x ^ (-(w656684 C A₁ a + A₁ + 6)) :=
    le_trans hw.w301840 (w250943 hT hx1 (by norm_num) (by linarith))
  have w102513 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    w250943 hT hx1 (by norm_num) (by linarith)
  have w836543 : T⁻¹ ≤ x ^ (-(w656684 C A₁ a + A₁ + 4)) := by
    have := w250943 (s := 1) (k := w656684 C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have w756493 : w938284 ≤ x ^ w656684 C A₁ a := w049581.trans (w682507.trans w310289)
  have hP1 : 1 ≤ x ^ w656684 C A₁ a := Real.one_le_rpow hx1 w745873
  have w149160 : (N₀ : ℝ) * κ ≤ x ^ w656684 C A₁ a := by push_cast at w880604; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ w656684 C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ w656684 C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ w656684 C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ w656684 C A₁ a := w946369.trans w310289
  have w308789 : 0 ≤ w555039 N₀ κ T o := by
    unfold w555039
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) w116903) (Real.rpow_pos_of_pos w404670 _).le
  have w156174 : w555039 N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold w555039
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ w656684 C A₁ a * x ^ (-(w656684 C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho w116903 (by linarith)
    rw [w353855 hx0 (show w656684 C A₁ a + -(w656684 C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w514924 : (2 : ℝ) * r ≤ n := by exact_mod_cast w492960
  have hr : (r : ℝ) ≤ x := by linarith
  have w367731 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      w353855 hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have w121756 : 0 ≤ (r : ℝ) ^ 2 * w555039 N₀ κ T o := mul_nonneg (sq_nonneg _) w308789
  have hO : (r : ℝ) ^ 2 * w555039 N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul w367731 w156174 w308789 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.w656361
  have w074194 : x ≤ w938284 := w601481.trans w019246
  have w736210 : 0 ≤ w938284 ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : w938284 ^ (-A) ≤ q := by rw [hA, hq]; exact w839971 hx0 w074194 (by linarith)
  have w097701 : T⁻¹ ≤ q :=
    w836543.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have w690640 : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' w836543 (inv_nonneg.2 w404670.le) (by linarith)
    rw [w353855 hx0 (show w656684 C A₁ a + -(w656684 C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have w555781 : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := w137266.trans h0.w917391
  have w823810 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w085968 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have w606556 : 0 ≤ Real.log x ^ 6 := pow_nonneg w823810 6
  have w730907 : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left w085968 (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have w277446 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have w638862 := hw.w421817
    rw [Real.rpow_neg w143865, Real.rpow_two] at w638862
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right w638862 (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have w186227 : 64 * (C ^ 4 * ε) ≤ 1 := by
    have w008945 : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) w730907 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right w008945 hε0]
  have hCf : 10 * C ^ 3 ≤ w201609 := by
    rw [w.w123981]; unfold v325187
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.w426881).le
    have h2 : (0 : ℝ) ≤ (w905775 C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : w094317 C A r N₀ κ w938284 T o ε
      = C ^ 2 * ε + C * w579128 T + C * ((r : ℝ) ^ 2 * w555039 N₀ κ T o) + w938284 ^ (-A) := by
    unfold w094317; ring
  have w944894 : w459056 C A r N₀ κ w938284 T o ε = C ^ 3 * ε + C ^ 2 * w579128 T
      + C ^ 2 * ((r : ℝ) ^ 2 * w555039 N₀ κ T o) + C * w938284 ^ (-A) + C * w579128 T := by
    unfold w459056 w094317; ring
  have w317364 : w750049 C A r N₀ κ w938284 T o δ = C ^ 3 * δ + C ^ 2 * w579128 T
      + C ^ 2 * ((r : ℝ) ^ 2 * w555039 N₀ κ T o) + C * w938284 ^ (-A) + C * w579128 T := by
    unfold w750049; ring
  have p1 := mul_le_mul_of_nonneg_left w400209 w819175
  have p2 := mul_le_mul_of_nonneg_left hO w819175
  have w042049 := mul_le_mul_of_nonneg_left w400209 w630840
  have w182631 := mul_le_mul_of_nonneg_left hO w630840
  have w682313 := mul_le_mul_of_nonneg_left hG w819175
  have w734003 := mul_le_mul_of_nonneg_right w012405 w190203
  have w868376 := mul_le_mul_of_nonneg_right w999404 w190203
  have w849435 := mul_le_mul_of_nonneg_right hC w190203
  have w268965 := mul_le_mul_of_nonneg_right w013491 hε0
  have w109661 := mul_le_mul_of_nonneg_right (w999404.trans w013491) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have w967918 := mul_le_mul_of_nonneg_right hCf w522544
  have w210787 := mul_le_mul_of_nonneg_right w013491 w522544
  have he0 : 0 ≤ w094317 C A r N₀ κ w938284 T o ε := by
    rw [heU]
    have := mul_nonneg w630840 hε0; have := mul_nonneg w819175 w087074; have := mul_nonneg w819175 w121756
    linarith
  have heB : w094317 C A r N₀ κ w938284 T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have w246520 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have w469853 : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ w823810 w246520 6
  have w156130 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have w667311 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.w050013
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) w667311.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') w667311.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have w607361 : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul w156130 w469853 w606556 hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have w740289 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left w607361 w190203)
      (mul_nonneg w190203 (mul_nonneg w143865 w606556)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have w780343 : w094317 C A r N₀ κ w938284 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have w456038 : w094317 C A r N₀ κ w938284 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ w094317 C A r N₀ κ w938284 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 w143865)
    have w475049 : w094317 C A r N₀ κ w938284 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB w143865)
      positivity
    have w303567 : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right w277446 (by positivity)
    have w824431 := mul_le_mul_of_nonneg_right w555781 w143865
    have w353047 := mul_le_mul_of_nonneg_right w740289 (sq_nonneg (n : ℝ))
    have w629055 : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have w110546 : C * w507534 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + w579128 T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * w555039 N₀ κ T o)
        + 2 * (C ^ 2 * w579128 T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + w579128 T := by
    unfold w507534; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.w804391; linarith
  have w347094 : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have w056727 : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have w570746 : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have w573381 : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w347094 hs0) w932776
  have w066881 := mul_le_mul_of_nonneg_left w056727 w932776
  have w894543 := mul_le_mul_of_nonneg_left w573381 w307765
  have w087246 := mul_le_mul_of_nonneg_left hO w932776
  have w358612 := mul_le_mul_of_nonneg_left w097701 w932776
  have w862949 := mul_le_mul_of_nonneg_left w690640 w932776
  refine ⟨?_, w780343, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [w944894]; linarith
  · rw [w944894]; linarith
  · rw [w317364]; linarith
  · rw [w110546, hs]; linarith

end w920300.v599355.w148757.w361931
