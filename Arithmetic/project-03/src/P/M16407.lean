module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140


private theorem w318135 {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (w690720 : 2 ≤ κ)
    (w958848 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have w336326 : 0 < κ := by linarith
  have w573381 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with w692773
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [w692773]
    field_simp
    ring
  have w350689 : a ≤ 1 := by
    rw [w692773, div_le_one w573381]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have w462571 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [w462571, mul_div_assoc', div_le_one (by positivity)]
    exact w958848
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have w853495 : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [w692773]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna w573381.le]

private theorem w718748 {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (w690720 : 2 ≤ κ)
    (w509160 : κ < d) (w958848 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (w035228 : κ * ν ≤ (1 - η) * e) (w341945 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have w336326 : 0 < κ := by linarith
  have w143865 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := w318135 hd w690720 w958848
  set lam : ℝ := κ - 2 with w605702
  have w740422 : 0 ≤ lam := by linarith
  have w460734 : 0 < lam := by
    rcases w740422.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have w570746 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have w745081 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left w035228 w740422
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← w341945]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 w336326.le
    have h4 : 2 + lam = κ := by rw [w605702]; ring
    rw [h4]
    nlinarith
  have w671926 : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have w886000 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ w745081 w671926 two_ne_zero
  have w462571 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ w886000 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [w605702]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at w462571
  have w579870 : 0 < d := by linarith
  have w833616 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have w137697 : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left w462571 w579870
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right w958848 hB
  exact lt_of_mul_lt_mul_left w137697 w833616.le

theorem w584251 : w292930 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨w690720, w958848⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with w499597
  set e : ℕ := w886195 n d t with he
  set K : ℕ := w356611 n d t with hK
  set h : ℕ := w210011 n d t with hh
  set r : ℕ := w298934 n d t with hr
  set k : ℕ := w117626 n d t with hk
  have w497973 : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have w455472 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have w782323 : h = w858573 (2 * (n - 1)) e + K + 4 * n := rfl
  have w454447 : w581183 n d t = 6 * h + e + 8 * (d + 2) := rfl
  have w576561 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have w149097 : k = (r ^ 2 + 1) * (w581183 n d t + (d + 2 * w772693 d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have w973858 : (r ^ 2 + 1) * w581183 n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show w581183 n d t ≤ w581183 n d t + (d + 2 * w772693 d t + 2) ^ 8 + 1 by omega)
    omega
  have w065317 : w581183 n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) w973858
  have w367731 : 2 ≤ r := by
    rw [w576561]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have w352667 : 64 * d ^ 2 ≤ e := by
    rw [w497973]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have w008275 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have w038583 : 4 ≤ e := by omega
  have w570746 : (2 * d) ^ 3 ≤ K := by
    have w223204 : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ w223204
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le w352667)
      _ = K := w455472.symm
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have w038255 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have w814361 : 0 < β := by rw [w499597]; positivity
  have w195375 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have w143865 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have w579870 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have w336326 : 0 < κ := by linarith
  have w537119 : κ + β ≤ d := by linarith
  have w215941 : κ ≤ d := by linarith
  have w509160 : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [w497973]; push_cast; ring
  have w840810 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast w038583
    linarith
  have w326949 : β * e = 32 * n * d ^ 2 := by
    rw [heR, w499597, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self w038255.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [w576561]; push_cast; ring
  have w795875 : β * r = 2 * n * (d + 1) := by
    rw [hrR, w499597, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self w038255.ne', mul_one]
  set η : ℝ := β / (4 * κ) with w978582
  have w313248 : 4 * κ * η = β := by
    rw [w978582, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) w336326).ne'
  have w458178 : 0 < η := div_pos w814361 (by linarith)
  have w863501 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right w690720 w458178.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg w814361.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with w099048
  have w572816 : κ * x = (1 - η) * (e : ℝ) := by
    rw [w099048, mul_div_assoc']
    exact mul_div_cancel_left₀ _ w336326.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) w840810.le) w336326.le
  have w652326 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right w215941 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [w326949]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq w840810.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * w572816
  have w203289 : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left w652326 w336326
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans w203289 (mul_le_mul_of_nonneg_right w537119 hx0)
  have w874153 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with w132548
  have w976881 : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have w874014 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have w707338 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with w393383
  have w206955 : t₀ + 4 * n = ν + 4 := by omega
  have w457404 : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast w206955
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left w976881 w336326.le
  have w524162 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right w690720 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg w458178.le w840810.le]
  have w946360 : 2 * ν ≤ e := by exact_mod_cast w524162
  have w563744 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d w563744
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := w455472.symm
  have w181692 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have w306636 : (0 : ℝ) < k := by linarith
  have w762077 : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ w306636]
    linarith
  have w341945 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * w313248 + (1 / 4 : ℝ) * w326949
  have w725415 := w718748 (n := n) (d := (d : ℝ)) (by omega) w579870 w690720 w509160 w958848 w840810
    (Nat.cast_nonneg ν) (by linarith) w341945
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, w725415⟩
  · unfold w526686
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ w581183 n d t by omega)) w973858,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), w367731, w814361, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have w328243 : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right w537119 (by linarith)
      linarith [mul_le_mul_of_nonneg_right w143865 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold w977675
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end w439130.v447140
