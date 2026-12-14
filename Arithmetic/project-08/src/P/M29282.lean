module
public import P.M31420

public section

namespace w387988

open w351061 NumberField Real Module Height

namespace w890344

variable {F : Type} [Field F] [NumberField F]

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private theorem w084723 (m : ℕ) (h : 200 ≤ m) : (2 : ℕ) ^ 200 ≤ w008360 m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem w529221 {p : ℕ} (hp : w336002 ≤ p) : (2 : ℝ) ^ 200 ≤ p := by
  have h : (2 : ℕ) ^ 200 ≤ w336002 := w084723 (2 ^ 160) (by norm_num)
  exact_mod_cast h.trans hp

theorem w441169 {p : ℕ} (hp : w336002 ≤ p) : 100 ≤ Real.log p := by
  have hl := Real.log_le_log (by positivity) (w529221 hp)
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  push_cast at hl
  linarith

theorem w724136 {L : ℝ} (hL : 100 ≤ L) : 2400 * L + 80000 ≤ L ^ 21 := by
  have w739633 : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hm : L * 100 ^ 20 ≤ L ^ 21 := by
    calc L * 100 ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_left w739633 (by linarith)
      _ = L ^ 21 := by ring
  norm_num at hm
  linarith

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w556068 (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) (fun _ => (1 : F))
  simpa [logHeight₁_one, totalWeight_eq_finrank] using h

theorem w241174 (x : F) : ht x ≤ ht (x / 1728) + 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1728 : (1728 : F) ≠ 0 := by exact_mod_cast (show (1728 : ℕ) ≠ 0 by norm_num)
  have hn : logHeight₁ (1728 : F) ≤ finrank ℚ F * 1728 := by
    have h := w556068 (F := F) 1728
    have w463900 := Real.log_le_sub_one_of_pos (x := (1728 : ℝ)) (by norm_num)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    nlinarith
  have hmul : logHeight₁ x ≤ logHeight₁ (x / 1728) + logHeight₁ (1728 : F) := by
    have := logHeight₁_mul_le (x / 1728) (1728 : F)
    rwa [div_mul_cancel₀ x h1728] at this
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem w392457 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem w873016 {x K : ℝ} {m : ℕ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (h : x ≤ K * Real.log x ^ m) : x ≤ (K * (2 * m) ^ m) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one] at h ⊢
    nlinarith
  have hx0 : 0 ≤ x := by linarith
  have w944736 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε : (0 : ℝ) < 1 / (2 * m) := by positivity
  have w463900 : Real.log x ≤ 2 * m * x ^ (1 / (2 * m : ℝ)) := by
    have := Real.log_le_rpow_div hx0 hε
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have w823810 : 0 ≤ Real.log x := Real.log_nonneg hx
  have w462571 : Real.log x ^ m ≤ (2 * m) ^ m * √x := by
    calc Real.log x ^ m ≤ (2 * m * x ^ (1 / (2 * m : ℝ))) ^ m := pow_le_pow_left₀ w823810 w463900 m
      _ = (2 * m) ^ m * √x := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
        congr 2
        field_simp
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hxs : x = √x * √x := (Real.mul_self_sqrt hx0).symm
  have hle : √x ≤ K * (2 * m) ^ m := by
    have : √x * √x ≤ (K * (2 * m) ^ m) * √x := by
      rw [← hxs]
      calc x ≤ K * Real.log x ^ m := h
        _ ≤ K * ((2 * m) ^ m * √x) := mul_le_mul_of_nonneg_left w462571 hK
        _ = (K * (2 * m) ^ m) * √x := by ring
    exact le_of_mul_le_mul_right this hs
  calc x = √x ^ 2 := by rw [sq, ← hxs]
    _ ≤ (K * (2 * m) ^ m) ^ 2 := pow_le_pow_left₀ hs.le hle 2

theorem w349076 (hR : w339591) : w519085 := by
  intro d A hA F _ _ hd W p hΔ hp hT w682118 hN
  have w627419 : 2 * finrank ℚ F + 1 < p := by rw [hd]; exact w682118
  have hL := w441169 hT
  have w351095 := w724136 hL
  have hD := w392457 (F := F)
  have hAD : 0 ≤ |A| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg A) hD
  have h0 := w552000 (w420111 W)
  have w157548 := w241174 (w420111 W)
  rcases hR F W p hΔ hp hT w627419 hN with w740289 | w062432
  · linarith
  by_cases hx : w420111 W / 1728 = 0 ∨ w420111 W / 1728 = 1
  · have hz : ht (w420111 W / 1728) = 0 := by
      rcases hx with hx | hx <;> rw [hx] <;> simp [ht, logHeight₁_zero, logHeight₁_one]
    linarith
  rw [not_or] at hx
  have habc := hA F hd (w420111 W / 1728) hx.1 hx.2
  have w072413 : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hD
  have w864840 : (1 : ℝ) / p ≤ 1 / 1200 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (w529221 hT))
  have hc : (23 / 24 + 1 / (p : ℝ)) * ht (w420111 W) ≤ (23 / 24 + 1 / 1200) * ht (w420111 W) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  linarith

theorem w249693 (hH : w519085) : w165375 := by
  intro c γ d A hI hA F _ _ hd W p hΔ w624850 hp hN
  have hD := w392457 (F := F)
  have hB : 0 ≤ 50 * |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg A)) hD
  have w600512 : 0 ≤ (d : ℝ) + 50 * |A| * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hK2 : (0 : ℝ) ≤ (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have hlast : (0 : ℝ) ≤ c * (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
    mul_nonneg hc0 (pow_nonneg (by linarith) γ)
  have w404670 : (0 : ℝ) ≤ w336002 := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hT : w336002 ≤ p
  swap
  · have : (p : ℝ) ≤ w336002 := by exact_mod_cast (not_le.mp hT).le
    linarith
  by_cases h2 : 2 * d + 1 < p
  swap
  · have : (p : ℝ) ≤ 2 * d + 1 := by exact_mod_cast not_lt.mp h2
    linarith
  have w774704 := hH d A hA F hd W p hΔ hp hT h2 hN
  have w102701 := hI F W p hΔ w624850 hp hN
  rw [hd] at w102701
  have h0 := w552000 (w420111 W)
  have w262360 : 0 ≤ Real.log p ^ 21 := pow_nonneg (by linarith [w441169 hT]) 21
  have hmono : ((d : ℝ) + ht (w420111 W)) ^ γ ≤
      ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp1 : (p : ℝ) ≤
      c * ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    w102701.trans (mul_le_mul_of_nonneg_left hmono hc0)
  by_cases w869464 : Real.log p ^ 21 ≤ d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)
  · have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
        (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
      pow_le_pow_left₀ (by linarith) (by linarith) γ
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  rw [not_le] at w869464
  have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
      (2 * Real.log p ^ 21) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp2 : (p : ℝ) ≤ (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by
    calc (p : ℝ) ≤ c * (2 * Real.log p ^ 21) ^ γ := hp1.trans (mul_le_mul_of_nonneg_left hm hc0)
      _ = (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by rw [mul_pow, ← pow_mul]; ring
  have w630198 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hK : (0 : ℝ) ≤ c * 2 ^ γ := mul_nonneg hc0 (pow_nonneg zero_le_two γ)
  have key := w873016 w630198 hK hp2
  have e : (2 * ((21 * γ : ℕ) : ℝ)) = 42 * γ := by push_cast; ring
  rw [e] at key
  linarith

end w890344

theorem w071784 : w890344 := fun hR =>
  ⟨w890344.w349076 hR, w890344.w249693 (w890344.w349076 hR)⟩

end w387988
