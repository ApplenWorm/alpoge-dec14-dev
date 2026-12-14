module
public import P.M72078
public import P.M05341

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w919776.w588219

open w883580

theorem w525386 (A : ℝ) (hA : 0 ≤ A) : ∃ Q : ℕ, 0 < Q ∧ A ≤ Real.log Q ∧ Real.log Q ≤ A + 1 := by
  have he : 1 ≤ Real.exp A := Real.one_le_exp hA
  refine ⟨⌈Real.exp A⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by have := Nat.le_ceil (Real.exp A); linarith)]
    exact Nat.le_ceil _
  · have h1 : (⌈Real.exp A⌉₊ : ℝ) ≤ Real.exp A * Real.exp 1 := by
      have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp A)).le
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    rw [Real.log_le_iff_le_exp (by have := Nat.le_ceil (Real.exp A); linarith), Real.exp_add]
    exact h1

theorem w809245 {T Λ S s : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hs0 : 0 ≤ s)
    (hs : s ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    5 * (Λ * w001460 ((T ^ 9)⁻¹) S) + 5 * T ^ (-((1 / 3 : ℝ) ^ 3)) + 10 * (T ^ (-((1 / 3 : ℝ) ^ 3)) * s) +
      2 * ((1 + 5) * T ^ (-((1 / 3 : ℝ) ^ 2)) * s) + 2 * (2 / T * s) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have w404670 : 0 < T := by linarith
  have w694113 : T ^ (-((1 / 3 : ℝ) ^ 3)) = T ^ (-(1 / 27 : ℝ)) := by norm_num
  have e2 : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (-(1 / 9 : ℝ)) := by norm_num
  have w089285 : T ^ (-((1 / 3 : ℝ) ^ 9)) = T ^ (-(1 / 19683 : ℝ)) := by norm_num
  rw [w694113, e2, w089285]
  have hx0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w303042 : 0 ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w238992 : T ^ (-(1 / 9 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hinv : 2 / T ≤ 2 * T ^ (-(1 / 27 : ℝ)) := by
    have : T ^ (-1 : ℝ) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at this
    rw [div_eq_mul_inv]
    linarith
  have w102513 : (T ^ 9)⁻¹ = T ^ (-9 : ℝ) := by
    rw [Real.rpow_neg w404670.le]
    norm_num
  have hk : w001460 ((T ^ 9)⁻¹) S ≤ 2 * T ^ (-3 : ℝ) := by
    unfold w001460
    rw [w102513]
    have ha : (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul w404670.le]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hb : T ^ (-9 : ℝ) * S ≤ T ^ (-6 : ℝ) := by
      calc T ^ (-9 : ℝ) * S ≤ T ^ (-9 : ℝ) * T ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg w404670.le _)
        _ = T ^ ((-9 : ℝ) + 1 / 1000) := (Real.rpow_add w404670 _ _).symm
        _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)) 2, ← Real.rpow_mul w404670.le]
      norm_num
    have h2n : 0 ≤ 2 * T ^ (-3 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _)
    calc Real.sqrt (3 * (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-9 : ℝ) * S)
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq h2n
  have w532320 : 0 ≤ w001460 ((T ^ 9)⁻¹) S := Real.sqrt_nonneg _
  have t1 : Λ * w001460 ((T ^ 9)⁻¹) S ≤ T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ)) :=
    mul_le_mul hΛ hk w532320 (Real.rpow_nonneg w404670.le _)
  have w368369 : 20 * (T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ))) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) := by
      rw [Real.rpow_add w404670, Real.rpow_add w404670]
    have hq : T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg w404670.le _) (Real.rpow_nonneg w404670.le _)
    nlinarith
  have w673434 : 62 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) =
        T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) := by
      rw [Real.rpow_add w404670, Real.rpow_add w404670]
    have hq : T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_nonneg w303042 hx0
    nlinarith
  have t2 : T ^ (-(1 / 27 : ℝ)) * s ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hs w303042
  have w823203 : (1 + 5) * T ^ (-(1 / 9 : ℝ)) * s ≤ 6 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul w238992 hs hs0 w303042
    nlinarith
  have w748634 : 2 / T * s ≤ 2 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul hinv hs hs0 (mul_nonneg (by norm_num) w303042)
    nlinarith
  have w874698 : T ^ (-(1 / 27 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := by
    nlinarith
  linarith

end w920300.Base.w919776.w588219

namespace w920300.Base.w919776.w588219

open w883580 w357961 w903466 w920300.v599355 w920300.Base

theorem w339015 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem w735806 (s : ℝ≥0) : 5 * min s (1 / 5) = min 1 (5 * s) := by
  have h5 : (5 : ℝ≥0) * (1 / 5) = 1 := mul_one_div_cancel (by norm_num)
  rcases le_total s (1 / 5) with hs | hs
  · have : 5 * s ≤ 1 := by
      calc 5 * s ≤ 5 * (1 / 5) := by gcongr
        _ = 1 := h5
    rw [min_eq_left hs, min_eq_right this]
  · have : 1 ≤ 5 * s := by
      calc (1 : ℝ≥0) = 5 * (1 / 5) := h5.symm
        _ ≤ 5 * s := by gcongr
    rw [min_eq_right hs, h5, min_eq_left this]

theorem w221972 (kl w202795 m i : ℕ) : (w144721 kl w202795 m i).v364617 m (-(kl : ℤ)) w202795 := by
  refine ⟨fun k j j' w610183 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · unfold w144721
    dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le | omega | gcongr
  · unfold w144721
    split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m - i - j ≤ 5 * m by omega)) zero_le
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  · have h0 : m - i - j = 0 := by omega
    have h1 : ¬ j < m := by omega
    simp [w144721, h0, h1]
  · unfold w144721 at w713276
    split_ifs at w713276
    all_goals first | omega | exact absurd rfl w713276

end w920300.Base.w919776.w588219
