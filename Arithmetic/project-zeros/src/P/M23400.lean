module
public import P.M14122
public import P.M01764
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

set_option maxHeartbeats 800000 in
theorem w358181 : ∀ (c₂ : ℝ) (cG cS : ℕ), w006728 1 c₂ cG →
    ∀ (ϑ A a₄ w176945 : ℝ) (K w430135 : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ w430135 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc : w816080) (h : ℝ), sc.n = n → x ^ w430135 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → w695342 w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (w270133 : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → w875043 η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      w270133 ≤ w176945 * n ^ 3 →
      w579524 cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      w992209 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) w270133 n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (w056248 : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ w056248 ∧ (2 : ℝ) ^ w056248 ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max w270133 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (w992209 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (w300169 e₀ w056248) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ w176945 K w430135 w370961 w292120 hAK w350645 w645461 B
  obtain ⟨x₁, hx₁⟩ := w878222
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop w370961).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|w176945| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT w597482 hTY w881476 hSup q _ w423175 hq3 r N M' g e₀ G' w270133 hr hN hM' w685318 hg
    hNM w245098 hG' he₀ w131366 w556666 S
  obtain ⟨⟨w681869, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |w176945| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have w232948 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w246520 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have w452582 : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ w430135 := by exact_mod_cast w645461
  have w185253 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have w807431 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have w702422 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have w464263 : (20000 : ℝ) ≤ w430135 := by
    linarith only [w452582, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), w807431, w702422, hK0]
  have w074860 : w430135 ≠ 0 := by omega
  have w318454 : x ≤ sc.T := (le_self_pow₀ hx1 w074860).trans hT
  have w404670 : 0 < sc.T := by linarith only [w318454, hx0]
  have w857782 : 1 ≤ sc.T := by linarith only [w318454, hx1]
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w116735 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have w356582 : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [w318454, hxb])
  have w667311 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have w437485 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w462197 : 0 < Real.log 2 := by linarith only [w667311]
  have w703352 : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) w232948
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left w246520 (abs_nonneg B)
    linarith only [h1, h2, w881476, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have w301983 : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have w337249 : ∀ p y : ℝ, 0 ≤ y → p ≤ (w430135 : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((w430135 : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (w430135 : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ w430135) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have w536135 : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (w430135 : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact w337249 _ _ hy hk
  have w600395 : ∀ y : ℝ, 0 ≤ y → 1 ≤ (w430135 : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using w536135 1 y hy (by simpa using hk)
  have w080501 : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have w448992 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 w292120
  have w113432 : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans w080501
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have w340616 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have w350130 : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w190203 : (0 : ℝ) < q := by linarith only [w094685]
  have w957931 : (0 : ℝ) < sc.T ^ 10 := pow_pos w404670 10
  have w146387 : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le w094685 (one_le_pow₀ w857782)
  obtain ⟨w056248, w220735, w609896⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [w146387])
    (show (1 : ℝ) < 2 by norm_num)
  have w041779 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ w056248 := by rw [pow_succ (2 : ℝ) w056248] at w609896; linarith only [w609896]
  have w269080 : (2 : ℝ) ^ w056248 ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact w220735
  have w374661 : Real.log ((2 : ℝ) ^ w056248) = w056248 * Real.log 2 := Real.log_pow _ _
  have w587153 : (w056248 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos w056248) w269080
    rw [w374661, Real.log_mul (mul_pos two_pos w190203).ne' w957931.ne', Real.log_mul two_ne_zero w190203.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have w606549 : Real.log q + 10 * Real.log sc.T ≤ (w056248 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [w146387]) w041779
    rw [w374661, Real.log_mul w190203.ne' w957931.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have w587157 : (w056248 : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [w587153, hq3, w703352, hxx, w350130, w437485, hx1]
  have w511720 : (w056248 : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left w667311.le (Nat.cast_nonneg w056248 : (0 : ℝ) ≤ w056248)
    linarith only [this, w587157, w340616]
  have w653294 : x ^ 2 ≤ w056248 := by
    have := mul_le_mul_of_nonneg_left (w437485.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg w056248 : (0 : ℝ) ≤ w056248)
    linarith only [this, w606549, w423175, w662980]
  have w124908 : e₀ + (G' + 1) * r ≤ w056248 := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ w056248 := w245098.trans ((hx₁ x w681869 n hn2).trans w653294)
    exact_mod_cast this
  have w704276 : e₀ ≤ w056248 := le_trans (Nat.le_add_right _ _) w124908
  have hlast : ∀ s, w300169 e₀ w056248 s ≤ w056248 := by
    intro s
    unfold w300169
    split_ifs <;> omega
  have w986674 : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) w340616
    exact h1.trans (w536135 10 _ (by norm_num) (by push_cast; linarith only [w464263]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos w404670 _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg w404670.le]
    have w754179 : x ≤ sc.T ^ (1 / 10 : ℝ) := w600395 _ (by norm_num) (by linarith only [w464263])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [w754179, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have w403374 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add w404670]
    congr 1
    norm_num
  have w839396 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add w404670, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have w812807 := mul_le_mul_of_nonneg_left hb ha0.le
  have w388925 := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have w122121 : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [w403374]
    linarith only [w812807, ha0]
  have w687105 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [w403374, w839396]
    linarith only [w812807, w388925, ha0]
  have w961853 : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos w404670 _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := w600395 _ (by norm_num) (by linarith only [w464263])
  have w920957 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add w404670]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow w404670]
    ring
  have w750927 : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos w961853).trans (by linarith only [])
  have w134156 : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact w536135 _ _ (by norm_num) (by push_cast; linarith only [w452582, w185253, w350645, w807431, w702422, hK0])
  have w402667 : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) w961853.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos w404670 _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add w404670, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have w429755 : x ≤ sc.T ^ (999 / 1000 : ℝ) := w600395 _ (by norm_num) (by linarith only [w464263])
  have w336380 : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [w429755, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, w336380]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [w920957, hlv, w750927, w134156, w402667, w961853]
  have w999059 : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have w501123 : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have w453341 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w737398 : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul w999059 (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) w737398
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [w113432] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left w501123 (mul_nonneg w737398 w113432.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := w337249 _ _ (by norm_num) (by linarith only [w452582, w185253, w807431, w702422, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := w453341.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have w767044 : 0 ≤ h := le_trans (pow_pos w404670 cG).le w556666.w935568
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : w270133 ≤ |w176945| * x ^ 3 :=
    w131366.trans ((mul_le_mul_of_nonneg_right (le_abs_self w176945) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max w270133 0 ≤ |w176945| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) w340616)
  have w952345 : max w270133 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) w340616
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one w113432).mpr (one_le_pow₀ hx1)
  have hD : w330231 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) w270133 ≤
      w330231 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max w270133 0) := by
    unfold w330231
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg w767044 (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := w920300.w502244.v568754.mono
    (D' := w330231 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max w270133 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have w816495 : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ w462197] at hG'
    exact hG'
  have w550517 : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos w113432, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 w232948)
    linarith only [this, w816495]
  have w856139 : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have w905775 : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ w300169 e₀ w056248 s := by
    intro s hs
    unfold w300169
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) w124908
  have w421463 : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [w856139, mul_nonneg w702422 w662980]
  have w858088 : ∀ s ≤ r, (r : ℝ) ^ 2 * (w300169 e₀ w056248 s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((w300169 e₀ w056248 s : ℕ) : ℝ) ≤ w056248 := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (w300169 e₀ w056248 s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans w511720) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, w448992]
  have w227430 : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have w349820 : ∀ s ≤ r, Real.log ((2 : ℝ) ^ w300169 e₀ w056248 s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((w300169 e₀ w056248 s : ℕ) : ℝ) * Real.log 2 ≤ w056248 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) w462197.le
    linarith only [h1, w587157, w986674]
  have w339976 : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 w462197.le
    linarith only [w856139, h2, w116735]
  have w123326 : (cG : ℝ) ≤ n := by linarith only [w301983, w702422]
  have w525998 : (cS : ℝ) ≤ n := by linarith only [w301983, w807431]
  have w981415 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) w597482.le
  have w028972 : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY w807431
    have h2 := mul_le_mul_of_nonneg_right w123326 w597482.le
    linarith only [h1, h2]
  have w362454 : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := w556666.w848283
    rw [hsn] at this
    linarith only [this]
  have w143962 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (w356582.trans hTY) w116735 (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul w525998 hTY w662980 (Nat.cast_nonneg _)
    linarith only [h1, h2, w981415]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY w702422
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [w301983, w807431]) w597482.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (w300169 e₀ w056248) G' (max w270133 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => w685318 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) w905775
    (by simp [w300169]) w550517
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    w421463 w858088 (hnx.trans w080501) (le_max_right _ _) (by linarith only [w952345, w448992]) w227430 (Real.rpow_pos_of_pos w404670 _).le w122121 w349820 w339976
    w028972 w362454 (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) w116735) (mul_nonneg w702422 w662980)) w143962
    (hSup r hrs _ _ hs1 hUT) w556666
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨w056248, max w270133 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    w041779, w269080, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one w113432.le), by linarith only [hinv], by linarith only [hinv, w952345],
    pow_nonneg w113432.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos w404670 _).le)
      (inv_nonneg.mpr w404670.le), w687105, Real.rpow_nonneg w113432.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [w350645])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end w920300.w665743
