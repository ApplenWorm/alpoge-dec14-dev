import P.M89925
import P.M02278

open scoped BigOperators
noncomputable section
namespace w439130.w949381

theorem w414049 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem w755252 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := w755252 (k + 3)
    rw [pow_succ]
    nlinarith

theorem w433243 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have w503105 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have w058584 := w755252 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have w466624 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (w414049 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with w850221
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl w466624) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left w466624 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

theorem w384700 (k s : ℕ) (hk : 1 ≤ k) :
    w864701 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have w532320 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold w164545; field_simp
  unfold w864701 w591178 w443216
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold w164545
  push_cast
  field_simp
  ring

theorem w707634 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (w414049 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have w683721 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) w683721
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem w199494 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem w532432 (k s : ℕ) (hk : 1 ≤ k) :
    w285131 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold w285131
  rw [w384700 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem w182000 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    w889255 d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : w889255 d n k s ≤ w714063 (k * k) (w285131 k s) :=
    w258432.1 (n * d) (k * k) (w285131 k s) (w285131 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := w258432.2 (k * k) (w285131 k s)
  have hX := w707634 k s hs
  have hw := (w414049 k).le
  have h3 : 8 * w285131 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [w532432 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have w576147 : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc w889255 d n k s ≤ (8 * w285131 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

theorem w246053 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : w197929 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  have hq : 0 < w443216 k := by unfold w443216; positivity
  have w795422 : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold w164545; field_simp
  have hr0 : 0 ≤ w164545 k / (k : ℝ) ^ 2 := by rw [w795422]; positivity
  have w963490 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : w164545 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [w795422, div_le_one (by positivity)]; linarith
  have w370123 : (k : ℝ) * (w164545 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [w795422, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w220495 : ∀ i ∈ Finset.Ioc 0 s,
      w591178 k s i ≤ 1 / (4 * w443216 k) * (w164545 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold w591178
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, w591178 k s i ≤ 1 / (4 * w443216 k) * (k * (w164545 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have w125360 : w864701 k s ≤ 1 / 2 := by
    rw [w384700 k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast w199494 k s hk
  have hqs : w443216 k * ∑ i ∈ Finset.Ioc 0 s, w591178 k s i ≤ (k * (w164545 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ w443216 k * (1 / (4 * w443216 k) * (k * (w164545 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold w197929
  linarith

theorem w631918 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    w769371 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have w532320 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * w164545 k) = 4 * (k : ℝ) ^ 4 := by unfold w164545; field_simp; ring
  have hc : w591178 k s 1 * w164545 k = 20 * (k : ℝ) ^ 2 * w864701 k s := by unfold w864701; field_simp
  have w437185 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := w199494 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold w769371
  rw [he, hc, w384700 k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (w707634 k s hs)
    have hw := (w414049 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem w581014 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have w596092 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (w414049 k) 6
  have w020316 := Nat.zero_le (k ^ 2)
  have w209388 := Nat.zero_le (k ^ 3)
  have w574720 := Nat.zero_le (k ^ 4)
  have w251368 := Nat.zero_le (k ^ 5)
  have w640571 := Nat.zero_le (k ^ 6)
  have := w433243 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem w205184 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have w596092 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (w414049 k) 6
  have w020316 := Nat.zero_le (k ^ 2)
  have w209388 := Nat.zero_le (k ^ 3)
  have w574720 := Nat.zero_le (k ^ 4)
  have w251368 := Nat.zero_le (k ^ 5)
  have w640571 := Nat.zero_le (k ^ 6)
  have := w433243 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem w831009 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have w466624 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (w414049 k) 3
  have w020316 := Nat.zero_le (k ^ 2)
  have w209388 := Nat.zero_le (k ^ 3)
  have := w433243 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem w890227 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := w414049 k
  have w306891 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := w433243 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [w306891]; omega)
  simpa using this

theorem w318463 (k : ℕ) : (w468242 k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [w468242]

theorem w430370 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    w769371 k s s / w468242 k < (w864701 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := w707634 k s hs
  have w125360 := w384700 k s hk
  have E2 := w205184 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ w864701 k s / 2 := by
    rw [w125360, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [w318463]; positivity)]
  calc w769371 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := w631918 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (w864701 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (w468242 k : ℝ) := by
        rw [w318463]; gcongr

theorem w056733 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ w864701 k s * w468242 k := by
  have hXD := w707634 k s hs
  have hX2 := w199494 k s hk
  have w926895 := w581014 k hk
  have w437185 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [w384700 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ w437185]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ w468242 k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) w926895.le
  exact_mod_cast hN

theorem w411071 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem w126792 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (w414049 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem w414897 (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (w166399 : 3 * k + 4 ≤ e)
    (w441559 : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < w468242 k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ w468242 k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ w468242 k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ w468242 k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have w842380 : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have w314605 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (w126792 k).trans (Nat.pow_le_pow_right (by norm_num) w166399)
  have w578897 : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (w411071 k hk).2.2.1
    omega
  have w053627 : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := w414049 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) w441559
  have w256699 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) w842380
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul w578897 (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) w578897)) (by omega)
    have w747348 : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ w314605
    have w583709 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := w256699
      _ ≤ w468242 k := hHL
  · have w277002 : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have w747348 : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left w277002 k
        _ = H ^ (2 * k) := by ring
    have w583709 : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have w462446 : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul w053627 w462446
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ w468242 k := hHL

theorem w241378 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    w889255 d n k s < w468242 k ∧
    (k + 1 : ℝ) * Real.log ((w889255 d n k s + 2) * (k + 1)) + 2 ≤ w164545 k / k * w468242 k ∧
    (k + 2) ^ (2 * k + 2) * ((w889255 d n k s + 2) ^ k + 8) ≤ w468242 k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := w411071 k hk
  have w860387 : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := w831009 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := w414897 k (w889255 d n k s) _ hk (w182000 d n k s hk hs hd hn)
    (hp.1.trans w860387) (hp.2.1.trans w860387) hE
  refine ⟨h1, ?_, h3⟩
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((w889255 d n k s : ℝ) + 2) * (k + 1) := by positivity
  have w463900 := Real.log_le_sub_one_of_pos hx
  have heq : w164545 k / k * (w468242 k : ℝ) = (w468242 k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold w164545; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((w889255 d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ w468242 k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem w295102 (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ w468242 k := by
  have w926895 := w581014 k hk
  have hp := (w411071 k hk).2.2.2.2
  have h3 := w126792 k
  have w462571 : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold w468242
  omega

theorem w206121 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (w468242 k) + k * Real.log (k + 1) + 2 ≤ w468242 k / (12 * (k : ℝ) ^ 3) := by
  have hw := w414049 k
  have w608183 := w890227 k hk
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w203211 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have w262360 : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have w647454 : Real.log (w468242 k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [w318463, Real.log_pow]
    exact mul_le_of_le_one_right w262360 w203211.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ w468242 k := by
    have w023742 := w126792 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) w023742
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ w468242 k := Nat.pow_le_pow_right (by norm_num) w608183.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ w468242 k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem w851835 (k s : ℕ) (hk : 1 ≤ k) : 0 < w864701 k s := by
  have hX2 := w199494 k s hk
  have w437185 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [w384700 k s hk]
  exact one_div_pos.mpr w437185

theorem w670335 : w832637 := by
  intro k s hk hs
  exact ⟨w430370 k s hk hs, w851835 k s hk, w056733 k s hk hs, w246053 k s hk hs, w241378 k s hk hs, w295102 k hk, w206121 k hk⟩

end w439130.w949381
