module

public import P.M08298

@[expose] public section

noncomputable section

namespace w920300.v599355.w800853.v000409

def w503547 (C₀ T h Θ Λ r M L R w007812 o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ w007812) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < w007812) ∧
  (w007812 ≤ Q * ϖ) ∧ (w007812 / ϖ ≤ Q) ∧ (0 ≤ w007812 / ϖ) ∧ (0 ≤ Real.log (6 * w007812)) ∧
  (Real.log (6 * w007812) ≤ 3 * Q) ∧ (w007812 * Real.log (6 * w007812) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ w007812 * Real.log (6 * w007812) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem v075138 (C₀ T h Θ Λ r M L R w007812 o S σ ϖ : ℝ) (K : ℕ) (w243701 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10000 * K) ≤ T) (w112154 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (w646872 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (w812362 : M ≤ Θ) (w831488 : 1 ≤ L) (w638520 : L ≤ Θ)
    (w569335 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ w007812)
    (w424376 : w007812 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (w122121 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (w274796 : σ = Real.sqrt (M * L) + 1) (w748304 : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, w503547 C₀ T h Θ Λ r M L R w007812 o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [w243701]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have w650868 : 1 ≤ Θ := by linarith
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have w819175 : 0 ≤ C₀ := by linarith
  obtain ⟨Q, w308868⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have w155282 : Θ ^ 2 ≤ Q := by rw [w308868]; exact pow_le_pow_right₀ w650868 (by omega)
  have w134156 : Θ ^ 3 ≤ Q := by rw [w308868]; exact pow_le_pow_right₀ w650868 (by omega)
  have w715732 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have w596838 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at w715732 ⊢; linarith
  have w307765 : 0 < Q := by linarith
  have w146387 : 1 ≤ Q := by linarith
  have w742333 : 100 * Θ ≤ Q := by
    linarith [w155282, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have w869645 : Q ^ 10000 ≤ T := by rw [w308868, ← pow_mul, Nat.mul_comm]; exact w671688
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ w146387 hn).trans w869645
  have w227398 : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ w146387 hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans w596838) (pow_pos w307765 k).le]
  have w337435 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have w539217 : T ^ 10 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans w112154
  have w970073 : T ≤ h := (le_self_pow₀ w857782 (by norm_num)).trans w539217
  have w767044 : 0 < h := by linarith
  have w420040 : 1 ≤ h := by linarith
  have w846707 : 0 < T⁻¹ := inv_pos.2 w404670
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
  have w038255 : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right w857782 w846707.le]
  have w845218 : 0 < ϖ := by rw [w748304]; linarith
  have w617433 : ϖ ≤ h := by rw [w748304]; linarith
  have w428888 : T ≤ ϖ := by
    rw [w748304]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT w404670.le]
  have w783453 : 1 ≤ ϖ := by linarith
  have w187776 : 0 < 1 / ϖ := one_div_pos.2 w845218
  have w683248 : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le w404670 w428888
  have w522119 : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel w845218.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos w404670 _
  have w109153 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w659561 : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [w109153, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ w146387).trans w659561
  have w070823 : u ≤ T := by rw [← w109153]; exact le_self_pow₀ hu1 (by norm_num)
  have w523881 : 0 < u⁻¹ := inv_pos.2 hu0
  have w391890 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have w994453 : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 w523881.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 w070823; rwa [one_div, one_div] at this
  have w074567 : o ≤ u⁻¹ := by
    refine w122121.trans ?_
    rw [hud, ← Real.rpow_neg w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w416263 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add w404670]; congr 1; norm_num
  have w241102 : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← w391890]; exact mul_le_mul_of_nonneg_right ((w227398 n 1000 hn).trans w659561) w523881.le
  have w759327 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have w306346 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w180663 : Real.log T ≤ Θ := (Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w420040)).trans w646872
  have hlh : Real.log h ≤ Θ := (Real.log_le_log w767044 (le_mul_of_one_le_right w767044.le w857782)).trans w646872
  have w604852 : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have w461334 : 0 ≤ Real.log (h * T) := Real.log_nonneg w306346
  have w727036 : 0 ≤ Real.log S := by rw [w604852]; linarith
  have w083527 : Real.log S ≤ 3 * Q := by rw [w604852]; linarith
  have w436804 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have w057649 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) w831488
  have w410059 : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul w812362 w638520 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have w344415 : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt w436804
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt w057649
  have w996282 : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt w410059).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [w274796]; linarith
  have w901466 : σ ≤ Q := by rw [w274796]; linarith
  have w940100 : σ ≤ T := by linarith
  have w605702 : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' w404670.ne']
  have w153720 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have w654789 : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) w940100
  have w740422 : 0 ≤ Real.log (σ / T⁻¹) := by rw [w605702]; linarith
  have w944163 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [w605702]; linarith
  have w367731 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have w483041 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have w478145 : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, w660390⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← w660390] at w569335
  obtain ⟨E, w426862⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← w426862] at w424376
  have w089491 : E ≤ Q := by
    rw [w426862, w308868, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le w650868 hK1
  have w552523 : X * ϖ ≤ w007812 := by rw [w748304]; exact w569335
  have w332333 : w007812 ≤ ϖ * E := by rw [w748304]; exact w424376
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc w845218; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ w367731; linarith
  have hXR : 1000 * R ≤ X := by
    rw [w660390]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) w478145]
  have hXC : 1000 * C₀ ≤ X := by
    rw [w660390]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le w367731 hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) w478145]
  have w582426 : R ≤ Q := by linarith
  have w655452 : C₀ ≤ Q := by linarith
  have w947872 : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) w845218.le
  have w640334 : 0 < w007812 := by linarith
  have w091643 : w007812 ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left w089491 w845218.le]
  have w346916 : w007812 / ϖ ≤ Q := (div_le_iff₀ w845218).2 w091643
  have w159312 : 0 ≤ w007812 / ϖ := div_nonneg w640334.le w845218.le
  have w917660 : 0 ≤ Real.log (6 * w007812) := Real.log_nonneg (by linarith)
  have w482747 : Real.log (6 * w007812) ≤ 3 * Q := by
    have h1 : 6 * w007812 ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left w617433 w307765.le,
        mul_nonneg (mul_nonneg w767044.le w307765.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul w767044.ne' (pow_pos w307765 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos w307765
    push_cast at h2
    linarith
  have w373706 : w007812 * Real.log (6 * w007812) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : w007812 * Real.log (6 * w007812) / ϖ = w007812 / ϖ * Real.log (6 * w007812) := by ring
    have a2 : w007812 / ϖ * Real.log (6 * w007812) ≤ Q * (3 * Q) := mul_le_mul w346916 w482747 w917660 w307765.le
    linarith
  have w186451 : 0 ≤ w007812 * Real.log (6 * w007812) / ϖ := div_nonneg (mul_nonneg w640334.le w917660) w845218.le
  have w984207 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have w181255 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have w726121 : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have w450860 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt w483041).trans_eq (Real.sqrt_sq hr0.le)
  have w347094 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have w533397 : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr w726121
  have w222101 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) w984207 w307765.le
  have w557463 : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, w181255]; ring
  obtain ⟨Y, w948063⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have w240912 : 0 < T ^ 6 := pow_pos w404670 6
  have w091767 : 1 ≤ T ^ 6 := one_le_pow₀ w857782
  have w597482 : 0 ≤ Y := by rw [w948063]; exact (mul_pos w767044 w240912).le
  have w840804 : h * T ≤ Y := by
    rw [w948063]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ w857782 (by norm_num)) w767044.le
  have w933409 : T ^ 6 ≤ Y := by rw [w948063]; exact le_mul_of_one_le_left w240912.le w420040
  have w658129 : h ≤ Y := by rw [w948063]; exact le_mul_of_one_le_right w767044.le w091767
  have w722820 : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have w886819 : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, w948063]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul w596838 w596838 (by norm_num) w307765.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos w307765 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ w857782 (by norm_num : 4 ≤ 10)).trans w539217).trans
        (le_self_pow₀ w420040 (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos w767044 w240912).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos w767044 (pow_pos w404670 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) w420040) (pow_pos w404670 3).le]
  have w338485 : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
      _ ≤ h := w539217
      _ ≤ h ^ 3 := le_self_pow₀ w420040 (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos w767044 3).le (one_le_pow₀ w857782)
  have w102513 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul w596838 w596838 (by norm_num) w307765.le]
  have w329873 : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ w306346 (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold w503547
  exact ⟨w308868, hud, w660390, w948063, hK, w650868, w404670, w857782, hr0, w819175, w155282, w596838, w307765, w146387, w742333, hQp,
    w227398, hQs, w337435, w539217, w767044, w420040, w846707, w038255, w845218, w617433, w428888, w783453, w187776, w683248, w522119,
    hu0, w659561, hu1, w070823, w523881, w391890, w994453, htu, w074567, w416263, w241102, w759327, w306346, w180663, w604852,
    w727036, w083527, w436804, w410059, hs0, w344415, hs1, w996282, hσ1, w901466, w940100, w605702, w153720, w654789, w740422,
    w944163, w367731, w483041, w478145, w552523, w582426, w655452, w640334, w091643, w346916, w159312, w917660, w482747, w373706,
    w186451, w984207, w726121, w450860, w347094, w533397, w222101, w557463, w240912, w091767, w597482, w840804, w933409, w658129,
    w722820, hS, w886819, hTS, w338485, w102513, w329873⟩

end w920300.v599355.w800853.v000409
