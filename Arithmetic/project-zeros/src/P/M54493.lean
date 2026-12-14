module
public import Mathlib
public import P.M61037

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w529376

theorem w710263 {T : ℝ} (w857782 : 1 ≤ T) {w975295 w444354 w855708 : ℕ} (hd : 1 ≤ w444354) (h : w975295 * (3 * w444354) ≤ w855708) :
    T ^ (-((w855708 : ℝ) / (3 * (w444354 : ℝ)))) ≤ (T ^ w975295)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le w857782
  have w795411 : (1 : ℝ) ≤ w444354 := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((w975295 * (3 * w444354) : ℕ) : ℝ) ≤ (w855708 : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem w421748 {T C Y Λ : ℝ} {a z A : ℕ} (w857782 : 1 ≤ T) (w819175 : 0 < C) (w364377 : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have w404670 : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos w404670 z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ w857782 hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left w364377 (pow_pos w404670 a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ w819175]; linarith
  exact h4.trans hΛ

theorem w839893 {T Y N : ℝ} {W m : ℕ} (w857782 : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have w519258 : 1 ≤ T ^ W := one_le_pow₀ w857782
  have w165729 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have w619423 : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ w165729 (by omega)) hV hV0 (by positivity)) hN
  refine ⟨w619423, fun V hV0 hV => w619423 V hV0 (hV.trans (le_self_pow₀ w519258 (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ w165729 (by omega)) (hV.trans (le_self_pow₀ w519258 (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem w503221 {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (w961853 : 0 < v) (w573381 : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (w404670 : 0 < T)
    (w376869 : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) w961853
  have w820765 : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have w299320 : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero w820765 (pow_pos w404670 _).ne') hrp.ne', Real.log_mul w820765 (pow_pos w404670 _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have w463900 := (Real.log_le_log hpos hle).trans_eq hR
  have w122429 : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans w376869
  have w251034 : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem w154249 {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (w512847 : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (w247130 : Real.log (4 * Z) ≤ ℓ) (w605665 : Real.log X ≤ (2 * m + 2) * ℓ)
    (w669199 : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) w512847).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have w911673 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem w622856 {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (w094685 : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) w094685
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem w752862 {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (w190203 : 0 < q) (hq : q ≤ m ^ (2 * B))
    (w857782 : m ^ (c + 2 * B + 3) ≤ T) (w944431 : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos w190203]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem w261539 {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem w773371 {m ℓ : ℝ} (w122429 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ w122429 hℓ 2
  nlinarith

theorem w278131 {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (w512847 : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [w261539 hm]

theorem w028071 {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (w076856 : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem w546308 {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (w857782 : 1 ≤ T) (w094685 : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (w376869 : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (w255117 : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, w255117 n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < w255117 n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ w255117 n) ∧ ∀ n : ℕ, (w255117 n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have w404670 : 0 < T := by linarith
  have w190203 : 0 < q := by linarith
  obtain ⟨e, w581236, he⟩ := w076393.w602340 (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782) (Real.one_le_rpow w094685 (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w094685 (by gcongr))
      (pow_pos w404670 a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos w404670 a)).ne'
  have w601272 : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos w404670 a).le; linarith [one_le_pow₀ (n := a) w857782]
  have w989297 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, w581236, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := w503221 w989297 (by exact_mod_cast hv1) w601272 (he n).2 w190203 w404670 w376869 hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem w480763 {T Y w691047 : ℝ} {W w809348 : ℕ} (hT : 2 ≤ T) (w722820 : 1 ≤ Y) (hY : Y ≤ T ^ w691047)
    (hBt : w691047 ≤ w809348) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (w809348 + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have w857782 : 1 ≤ T := by linarith
  have w602375 : 1 ≤ T ^ W := one_le_pow₀ w857782
  have w881476 : Y ≤ T ^ w809348 := by
    have h := Real.rpow_le_rpow_of_exponent_le w857782 hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) w602375⟩
  calc 2 * Y * T ^ W ≤ T * T ^ w809348 * T ^ W := by gcongr
    _ = T ^ (w809348 + 1 + W) := by ring

theorem w783701 {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem w899340 {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (w512847 : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (w032197 : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (w605665 : Real.log X ≤ (2 * m + 2) * ℓ) (w881253 : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (w669199 : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) w032197).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) w881253) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact w154249 hN hA w512847 hX hNX h2 w605665 (by linarith) hℓ hm

end w883580.Field.v690086.w529376
