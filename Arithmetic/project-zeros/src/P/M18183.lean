module
public import P.M46020

@[expose] public section

noncomputable section

namespace w920300.Base.w013444.w306008

open w883580 w920300

variable {C₀ C w915899 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : w816080} {h ε Θ : ℝ} {n κ w625294 N : ℕ}
  (H : w306008 C₀ C w915899 ϑ B K ce x sc h ε Θ n κ w625294 N)
include H

theorem w315591 : v477383.w142918 (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.w501820
  have w102513 := H.w729447
  have hh := H.w398418
  have hc := (w124261 C₀ K).1
  have w240912 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.w712866
  have w414016 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have w944431 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, w102513, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right w240912 (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ w849719 C₀ K := pow_le_pow_right₀ w646872 (by omega)
      _ ≤ sc.ω.Λ := H.hS.w659948

theorem w134444 {m : ℕ} (hm : m ≤ w849719 C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.w304993 hm).trans H.w671688

theorem w998467 : Θ ^ K ≤ sc.T := H.w134444 (by have := (w124261 C₀ K).2; omega)

theorem w371881 : (N : ℝ) ≤ sc.T := H.w360284.trans (H.w134444 (by have := (w124261 C₀ K).2; omega))

theorem w969241 : Θ ^ (2 * K + w986759 C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.w304993
  have h0 : 0 ≤ Θ ^ (2 * K + w986759 C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + w986759 C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.w671688
  calc Θ ^ (2 * K + w986759 C₀ + 5) = ((Θ ^ (2 * K + w986759 C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem w602064 : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.w304993
  have w155282 : 2 ≤ Θ := by linarith [H.w251914, H.w719298]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.w360284 w155282 (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + w986759 C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.w969241

theorem w692784 : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.w501820]) _

theorem w564146 (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.w740938
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.w719298 (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem w934843 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.w098468
  have hh := H.w398418
  have w767044 : (0 : ℝ) ≤ h := by linarith
  have hk := H.w996954
  have hC := H.hC
  have hΘ := H.w304993
  have h3 : 0 < w225737 C₀ w915899 := by unfold w225737; have := abs_nonneg w915899; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le w767044) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (w225737 C₀ w915899 * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.w945996.trans (mul_le_mul_of_nonneg_left H.w578708 (mul_pos h3 H.w054410).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * w225737 C₀ w915899 * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) w767044) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (w225737 C₀ w915899 * n * n)) ≤
      4 * C * w225737 C₀ w915899 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (w225737 C₀ w915899 * n * n))
        = C * w225737 C₀ w915899 * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * w225737 C₀ w915899 * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.w746985 hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * w225737 C₀ w915899 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have w425667 : (n : ℝ) ^ w986759 C₀ ≤ Θ ^ w986759 C₀ :=
    pow_le_pow_left₀ (by positivity) (H.w660491.trans H.w719298) _
  have w624511 : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + w986759 C₀) := by
    rw [pow_add]
    exact mul_le_mul H.w360284 (H.w156019.trans w425667) (by positivity) (by positivity)
  have hxK : 4 * C * w225737 C₀ w915899 * 10 ^ 9 ≤ Θ := H.hxK.trans H.w719298
  have w886459 : Θ ^ (2 * K + 1 + w986759 C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.w134444 (by have := (w124261 C₀ K).2; omega)
  have hT := H.w501820
  have w414016 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + w986759 C₀) := by positivity
  have hQ : 0 ≤ 4 * C * w225737 C₀ w915899 * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have w407511 : 4 * C * w225737 C₀ w915899 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * w225737 C₀ w915899 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * w225737 C₀ w915899 * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + w986759 C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul w624511 hxK hQ hq) w767044
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (w886459.trans w414016) w767044
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans w407511

theorem w148146 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.w501820
  have hh := H.w398418
  have w767044 : (0 : ℝ) ≤ h := by linarith
  have hc := (w124261 C₀ K).1
  have w236722 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.w712866
  obtain ⟨s, hs0, w122819⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg w767044 _, Real.rpow_inv_natCast_pow w767044 (by norm_num)⟩
  have w122025 : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [w122819, ← pow_mul]; exact w236722
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have w944431 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.w712866
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans w122025
  have w463900 : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left w944431 w767044
        _ = s ^ 8 := by rw [← w122819]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have w404670 : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have w376869 : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.w729447
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) w404670
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) w122025 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left w463900 w404670
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right w376869 hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← w122819]; ring

end w920300.Base.w013444.w306008
