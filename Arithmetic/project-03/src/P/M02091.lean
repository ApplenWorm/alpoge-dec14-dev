module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140

private theorem w177023 (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ w027890 n s := by
  unfold w027890
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem w801942 (hC : w654539) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * w027890 n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (w458178 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * w027890 n s < 1 := by
  have w336326 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have w114572 : 0 ≤ 1 / κ := (one_div_pos.mpr w336326).le
  have hκs : 0 ≤ κ * s := mul_nonneg w336326.le hs0
  have hI0 : 0 ≤ w027890 n (1 / κ) := w177023 n w114572 (by linarith)
  have hcvx : w027890 n ((κ * s) * (1 / κ)) ≤ (κ * s) * w027890 n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) w114572 hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s w336326.ne'
  rw [hss] at hcvx
  have w084702 : (d : ℝ) * w027890 n s ≤ 1 - η := by
    calc (d : ℝ) * w027890 n s ≤ d * ((κ * s) * w027890 n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * w027890 n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have w731842 : 0 < 4 / e := div_pos (by norm_num) he
  have w921895 : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have w413039 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n w731842.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr w458178.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * w027890 n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * w027890 n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left w084702 w921895.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt w921895
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right w413039 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem w066494 : w231687 := by
  intro hC n d t hn hd κ hκ hβ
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
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [w497973]; push_cast; ring
  have w840810 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast w038583
    linarith
  have w908112 : (0 : ℝ) < (e : ℝ) + 4 := by linarith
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
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with w099048
  have w572816 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [w099048, mul_div_assoc']
    exact mul_div_cancel_left₀ _ w336326.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) w908112.le) w336326.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have w652326 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [w326949]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq w908112.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * w572816
  have w203289 : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left w652326 w336326
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans w203289 (mul_le_mul_of_nonneg_right w537119 hx0)
  have w874153 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with w902749
  have w729679 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have w115282 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have w880662 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with w132548
  set t₀ : ℕ := N + 2 - 4 * n with w393383
  have w678936 : ν + 2 = N := by omega
  have w206955 : t₀ + 4 * n = N + 2 := by omega
  have w543610 : (ν : ℝ) + 2 = N := by exact_mod_cast w678936
  have w457404 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast w206955
  have w215666 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left w729679 w336326.le
  have w490374 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right w690720 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg w458178.le w908112.le]
  have w287166 : 2 * N ≤ e + 4 := by exact_mod_cast w490374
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
  have w341945 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ w840810]
    have w928754 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * w313248 + (1 / 4 : ℝ) * w326949
    have w278147 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [w928754]
      linarith [mul_le_mul_of_nonneg_right (le_trans w215941 w278147) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this w336326
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [w543610, mul_div_assoc', div_le_iff₀ w908112]
    linarith
  have w725415 := w801942 hC (d := d) (by omega) w690720 w958848 w840810 w341945 w458178
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, w725415⟩
  · unfold w526686
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ w581183 n d t by omega)) w973858,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), w367731, w814361, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have w328243 : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left w537119 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right w143865 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold w977675
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end w439130.v447140
