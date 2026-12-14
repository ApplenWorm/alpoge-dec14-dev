module
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.w176961

def w986759 (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem w505143 (c : ℕ) : 1 ≤ w986759 c := by
  unfold w986759; nlinarith [Nat.zero_le c]

theorem w540756 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ w986759 c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem w924831 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ w986759 c :=
  w540756 c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem w884939 {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem w217813 {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (w884939 hT) K

theorem w948416 {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem w138850 {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure v999155 (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ w986759 c ≤ lam
  w789422 : 0.96 * lam < lo
  w375500 : lo < hi
  hi_lt : hi < 1.09 * lam
  w084376 : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace v999155

variable {c : ℕ} {T lam lo hi S : ℝ} (h : v999155 c T lam lo hi S)
include h

theorem w501820 : 1 ≤ T := by linarith [h.two_le]

theorem w962706 : T ≤ lam := by
  have := pow_le_pow_right₀ h.w501820 (w505143 c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem w821336 : 2 ≤ lam := h.two_le.trans h.w962706

theorem w970058 : 0 < lo := by linarith [h.w789422, h.w821336]

theorem w000700 : 1 ≤ lo := by linarith [h.w789422, h.w821336]

theorem w846955 : 1 ≤ hi := by linarith [h.w000700, h.w375500]

theorem w255034 : hi ≤ 2 * lam := by linarith [h.hi_lt, h.w821336]

theorem w951755 : hi ≤ lam ^ 2 := by nlinarith [h.w255034, h.w821336]

theorem w934591 : hi < 2 * lo := by linarith [h.hi_lt, h.w789422, h.w821336]

theorem w842204 : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ w217813 h.two_le _

theorem w988571 : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem w572039 : 1 ≤ S := by nlinarith [h.w988571, h.two_le]

theorem w260161 : T ≤ S := by nlinarith [h.w988571, h.two_le]

theorem w624769 : S ≤ lam ^ (9 * (c + 1)) :=
  h.w842204.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.w962706 _)

theorem w108174 : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.w624769 h.w951755 (by linarith [h.w846955]) (pow_nonneg (by linarith [h.w821336]) _)

theorem w250507 : 1 ≤ hi * S := by nlinarith [h.w846955, h.w572039]

theorem w241628 : lam ≤ lam ^ w986759 c :=
  le_self_pow₀ (by linarith [h.w821336]) (by have := w505143 c; omega)

theorem w391801 : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ w986759 c := by
  rw [← pow_mul]
  exact w948416 (by linarith [h.w821336]) (by linarith [h.w250507]) h.w108174
    (w540756 c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem w963993 : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.w572039]) (by nlinarith [h.w846955, h.w572039]) 50

theorem w004518 : S ^ c ≤ T ^ w986759 c :=
  w948416 h.w501820 (by linarith [h.w572039]) h.w842204 (w540756 c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem w748208 : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.w970058]
    nlinarith [mul_le_mul_of_nonneg_left h.w934591.le (by linarith [h.w572039] : (0 : ℝ) ≤ S)]
  have w337249 : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.w842204, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.w572039]) (by linarith [h.w846955])) h.w970058.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    w948416 h.w501820 h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ w986759 c :=
    w138850 h.two_le (w540756 c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.w789422, h.pow_le, h.w821336]

theorem w734137 : 2 * (hi * S) ^ c ≤ lam ^ w986759 c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    w948416 (by linarith [h.w821336]) (by linarith [h.w250507]) h.w108174 le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ w986759 c :=
    w138850 h.w821336 (w540756 c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem w756376 : (hi * S) ^ c ≤ lam ^ w986759 c := by
  have := h.w734137
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.w250507]) c
  linarith

theorem w025366 : 4 * S ^ 20 ≤ lam ^ w986759 c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    w948416 h.w501820 (by linarith [h.w572039]) h.w842204 le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ w986759 c :=
    pow_le_pow_right₀ h.w501820 (w924831 c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.w241628]

theorem v351515 : S ^ 3 + 1 ≤ T ^ w986759 c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    w948416 h.w501820 (by linarith [h.w572039]) h.w842204 le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.w572039
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ w986759 c :=
    w138850 h.two_le (w924831 c (A := 28) (by norm_num) (by omega))
  linarith

theorem w239247 : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem v050269 : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ w986759 c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    w948416 h.w501820 (by linarith [h.w572039]) h.w842204 le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ w986759 c :=
    w138850 h.two_le (w924831 c (A := 271) (by norm_num) (by omega))
  have w938736 : S ≤ S ^ 30 := le_self_pow₀ h.w572039 (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.w239247.trans w938736) (by linarith [h.w846955])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ w986759 c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.w821336])
  nlinarith [h.w821336]

theorem w495478 : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.w239247 (by linarith [h.w846955])).trans
    (le_self_pow₀ h.w250507 (by norm_num))

theorem w205103 : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.w821336])).2 h.w084376

theorem w896229 : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ w986759 c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (w986759 c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ w986759 c := by
    have : 10 ^ 6 ≤ w986759 c := w540756 c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have w911673 : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (w986759 c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.w205103]

theorem w581138 : Real.log ((hi * S) ^ 50) ≤ S := by
  have w798747 := h.w896229
  have hS := h.w988571
  rw [Real.log_pow, Real.log_mul (by linarith [h.w846955]) (by linarith [h.w572039])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.w846955]) h.w255034
    rw [Real.log_mul (by norm_num) (by linarith [h.w821336])] at e
    linarith [h.w205103, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.w572039]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 w798747) (by linarith : (0 : ℝ) ≤ T)]

theorem w595755 : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have w798747 := h.w896229
  have hS := h.w988571
  have w404670 : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem w183099 : 4 * w001460 (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have w798747 := h.w896229
  have w404670 : 0 < T := by linarith
  unfold w001460
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul w404670.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have w694113 : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have w033666 : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [w694113, w033666]
    have w911673 : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem w266981 : v918804 S ≤ (T ^ 4)⁻¹ := by
  unfold v918804
  rw [inv_pow]
  have w404670 : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ w404670.le h.w260161 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.w572039 (by norm_num)

theorem w816572 : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem w667196 : (T ^ w986759 c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.w572039]) c) h.w004518

end v999155

end w883580.w176961
