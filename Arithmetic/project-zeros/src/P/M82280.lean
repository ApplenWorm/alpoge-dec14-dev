module

public import P.M41946

@[expose] public section

noncomputable section

namespace w920300.v476373.w479958

variable {B T : ℝ}

def w729094 (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem w729094.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : w729094 B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : w729094 B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem w729094.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : w729094 B T x i j)
    (hy : w729094 B T y k l) : w729094 B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem w729094.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : w729094 B T x i j)
    (hy : w729094 B T y k l) : w729094 B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem w729094.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : w729094 B T x i j) (n : ℕ) :
    w729094 B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem w729094.w224864 (hT : 2 ≤ T) (a : ℕ) : w729094 B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem w729094.v929462 (hB : 1 ≤ B) : w729094 B T B 1 0 := ⟨by linarith, by simp⟩

theorem w729094.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : w729094 B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem w729094.v558824 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : w729094 B T y i j) :
    w729094 B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem w729094.v222264 {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : w729094 B T x i j) :
    w729094 B T (Real.log x) i j :=
  hx.v558824 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem w729094.v439806 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : w729094 B T x i j)
    (hy : w729094 B T y k l) : w729094 B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem w729094.w957818 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : w729094 B T x i j) (hy : w729094 B T y k l) (n : ℕ) :
    w729094 B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem w729094.w255397 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : w729094 B T x i j) (hyz : w729094 B T (y * z) k l) (n : ℕ) :
    w729094 B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem w729094.v524025 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : w729094 B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem w729094.v908994 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : w729094 B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem w405042 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem w477123 {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem w241976 {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem w028539 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem w814621 {d w809109 : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ w809109)
    (w251034 : w809109 ≤ T) :
    w729094 B T (B * T ^ cH + w809109 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have w944431 : (2:ℝ) ≤ T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ w857782
  have w400209 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ w857782
  have h2 : w729094 B T 2 0 1 := w729094.small (by norm_num) w944431
  have hP2 := (w729094.w224864 (B := B) w944431 cH).add hB w944431 h2
  have w916902 : w729094 B T w809109 0 1 := w729094.small (by linarith) w251034
  have w379370 := (h2.mul hB w944431 hP2).v439806 hB w944431 (w729094.w224864 w944431 (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := w405042 (by linarith) w400209
  exact (((w729094.v929462 hB).mul hB w944431 (w729094.w224864 w944431 cH)).add hB w944431
    ((w916902.mul hB w944431 hP2).mul hB w944431 (w379370.v222264 h1))).mono hB w944431 (by omega) (by omega)

theorem w876169 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (w595136 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg w404670.le _)
  have w350689 : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ w857782 (by omega)))
  have w291740 : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg w404670.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos w404670 2).ne'
  have w526418 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg w595136 (inv_nonneg.2 (pow_nonneg w404670.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := w028539 hT (by norm_num)
  have w190203 : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg w404670.le _)
  have w728137 : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul w291740 hq w190203 zero_le_one
  have w034449 : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg w526418 w190203
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul w350689 w728137 w034449 (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end w920300.v476373.w479958

namespace w920300.v476373.w268614

open w920300.v476373.w479958

theorem w614177 {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (w120835 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have w944431 : (2:ℝ) ≤ T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w404670 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ w404670 (le_self_pow₀ w857782 (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos w404670 _) w404670) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ w857782 (by omega)
  · have h := (((w729094.v929462 (T := T) hB).mul hB w944431 (w729094.w224864 w944431 c'')).v439806 hB w944431
      (w729094.w224864 w944431 c)).pow hB w944431 20
    exact (h.v524025 hB w944431 (by omega) (by omega)).trans hΛ
  · exact (w729094.small (B := B) w404670.le le_rfl).v908994 hB w944431 (by omega) (by omega)
  · exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega))

theorem w547103 {T B d w809109 Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ w809109)
    (w251034 : w809109 ≤ T) (w120835 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + w809109 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have w944431 : (2:ℝ) ≤ T := by linarith
  have hI := w814621 (c := c) (cH := cH) hT hB hd hdc w251034
  have hd' : w729094 B T d 0 1 := w729094.small (by linarith) (hdc.trans w251034)
  have w376869 : w729094 B T 8 0 1 := w729094.small (by norm_num) (by linarith)
  have h2 : w729094 B T 2 0 1 := w729094.small (by norm_num) w944431
  have hP2 := (w729094.w224864 (B := B) w944431 cH).add hB w944431 h2
  have h := (hd'.mul hB w944431 ((w376869.mul hB w944431 hP2).mul hB w944431 hI)).w957818 hB w944431
    (w729094.w224864 w944431 (c + 10)) 3
  exact (h.v524025 hB w944431 (by omega) (by omega)).trans hΛ

theorem w654004 {T B d w809109 Λ : ℝ} {c cH c'' c' w807418 : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (w807418 : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ w809109) (w251034 : w809109 ≤ T) (w120835 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (w807418 * (T ^ cH + 2)) * (w807418 : ℝ) ^ 3 * (w807418 * (B * T ^ cH) + w809109 * w807418 * (w807418 * (T ^ cH + 2)) *
        Real.log (2 * (w807418 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (w807418 * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      w807418 * (B * T ^ cH) + w809109 * w807418 * (w807418 * (T ^ cH + 2)) * Real.log (2 * (w807418 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * w807418 * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have w944431 : (2:ℝ) ≤ T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w404670 : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ w857782
  have w400209 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ w857782
  have h2 : w729094 B T 2 0 1 := w729094.small (by norm_num) w944431
  have w376869 : w729094 B T 8 0 1 := w729094.small (by norm_num) (by linarith)
  have hd' : w729094 B T d 0 1 := w729094.small (by linarith) (hdc.trans w251034)
  have hn : w729094 B T (w807418 : ℝ) 0 1 := w729094.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have w916902 : w729094 B T w809109 0 1 := w729094.small (by linarith) w251034
  have hP2 := (w729094.w224864 (B := B) w944431 cH).add hB w944431 h2
  have w683593 := hn.mul hB w944431 hP2
  have h1 : (1:ℝ) ≤ 2 * (w807418 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    w405042 (by rw [hdn]; nlinarith) w400209
  have w513829 := (hn.mul hB w944431 ((w729094.v929462 hB).mul hB w944431 (w729094.w224864 w944431 cH))).add hB w944431
    (((w916902.mul hB w944431 hn).mul hB w944431 w683593).mul hB w944431
      (((h2.mul hB w944431 w683593).v439806 hB w944431 (w729094.w224864 w944431 (c + 10))).v222264 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB w944431 (((w376869.mul hB w944431 w683593).mul hB w944431 (hn.pow hB w944431 3)).mul hB w944431 w513829)).v524025
      hB w944431 (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB w944431 w683593).v908994 hB w944431 (by omega) (by omega)
  · exact w513829.v908994 hB w944431 (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg w404670.le _)) (inv_nonneg.2 (pow_nonneg w404670.le _))
    have hdt : (w807418 : ℝ) * T⁻¹ ≤ 1 := by
      calc (w807418 : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 w404670.le)
        _ = 1 := mul_inv_cancel₀ w404670.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := w028539 hT (by norm_num)
    have w190203 : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg w404670.le _)
    have w728137 : (w807418 : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq w190203 zero_le_one
    calc 20 * (w807418 : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((w807418 : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem w819187 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (w595136 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  w876169 hT hc w595136 hN

theorem w458822 {T B d w809109 Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ w809109) (w251034 : w809109 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (w120835 : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    w725528.w108838 d w809109 N (2 * (T ^ cH + 2))
      (B * T ^ cH + w809109 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have w944431 : (2:ℝ) ≤ T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ w857782
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ w857782 (by omega)
    linarith
  have hI := w814621 (c := c) (cH := cH) hT hB hd hdc w251034
  have h2 : w729094 B T 2 0 1 := w729094.small (by norm_num) w944431
  have h4 : w729094 B T 4 0 1 := w729094.small (by norm_num) (by linarith)
  have w376869 : w729094 B T 8 0 1 := w729094.small (by norm_num) (by linarith)
  have hd' : w729094 B T d 0 1 := w729094.small (by linarith) (hdc.trans w251034)
  have w916902 : w729094 B T w809109 0 1 := w729094.small (by linarith) w251034
  have hN' : w729094 B T N 0 2 := (w729094.w224864 w944431 2).v558824 (by linarith) hN
  have hP2 := (w729094.w224864 (B := B) w944431 cH).add hB w944431 h2
  have hA := hN'.mul hB w944431 ((h2.mul hB w944431 hP2).add hB w944431 h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have w094685 := w477123 (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have w831488 := (((h2.mul hB w944431 hA).mul hB w944431 (hN'.mul hB w944431 (w729094.w224864 w944431 (c + 10)))).v558824
    (by linarith [w094685.1]) w094685.2).v222264 w094685.1
  have w513829 := (hN'.mul hB w944431 hI).add hB w944431 (((w916902.mul hB w944431 hN').mul hB w944431 hA).mul hB w944431 w831488)
  have hA2 := hN'.mul hB w944431 ((h2.mul hB w944431 hA).add hB w944431 h2)
  have w969859 : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have w423175 := w241976 (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB w944431 hA2).mul hB w944431 (w729094.w224864 w944431 (c + 10))).v558824
    (by linarith [w423175.1]) w423175.2).v222264 w423175.1
  have hK := (hN'.mul hB w944431 w513829).add hB w944431 (((w916902.mul hB w944431 hN').mul hB w944431 hA2).mul hB w944431 hL2)
  unfold w725528.w108838
  refine ⟨w513829.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB w944431 (((w376869.mul hB w944431 hA).mul hB w944431 (hN'.pow hB w944431 3)).mul hB w944431 w513829)).w255397
      hB w944431 ((w729094.w224864 w944431 c).mul hB w944431 (h4.mul hB w944431 hN')) 3).v524025 hB w944431 (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB w944431 (((w376869.mul hB w944431 hA2).mul hB w944431 (hN'.pow hB w944431 3)).mul hB w944431 hK)).w255397
      hB w944431 ((w729094.w224864 w944431 c).mul hB w944431 h4) 3).v524025 hB w944431 (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB w944431 hA2).v908994 hB w944431 (by omega) (by omega)
  · exact hK.v908994 hB w944431 (by omega) (by omega)

end w920300.v476373.w268614
