module

public import P.M39691
public import P.M02033
public import P.M28884

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w020015

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w443571 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      w231743.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (w231743.sc.n : ℝ) ≤ R.Z ∧ w668408 w231743.w R.sc' w231743.sc.n w231743.q ∧
      0 ≤ w231743.w182585 ∧ w231743.w182585 ≤ R.β * R.Z ∧ (R.r' : ℝ) * w231743.a₀ ≤ w231743.w182585 ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (4 * (Fintype.card R.w558414 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨w943003, hF⟩ := hF w402844 w380836 w908345 w066321 c B
  obtain ⟨w625762, w065023, hB⟩ := w797940.w641148 ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max w943003 w625762, fun w231743 R hx => ?_⟩
  have hxF : w943003 ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxB : w625762 ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, w223311, -, -, -, -, -, hP, -⟩ := hF w231743 R hxF
  obtain ⟨w110087, w567680⟩ := hB w231743.x hxB
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans w065023 hxB
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have w922451 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have hS := w231743.w370779
  have w857782 : (1 : ℝ) ≤ w231743.sc.T := by linarith [w231743.sc.w487912]
  have w420040 : (1 : ℝ) ≤ w231743.h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w206306 : (1 : ℝ) ≤ w231743.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w420040 w857782)) hS.w406919
  have w726002 : w231743.sc.lo ≤ w231743.sc.Y := w231743.sc.w498222
  have w146394 : Real.log w231743.sc.Y ≤ B * Real.log w231743.x := hS.w771002
  have hn : w231743.sc.n = ⌈w231743.x⌉₊ := hS.n_eq
  have hnx : (w231743.sc.n : ℝ) ≤ w231743.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have w543909 : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
  have w375737 : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.w423972
  have w654390 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have w391172 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) w375737
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have w591385 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have w615725 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log w231743.x := by
    have h1 := Real.log_le_log (by linarith) R.w993878
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have w296257 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have w823871 := w231743.w455381
  have w327929 := w231743.w141350
  have w480655 : (0 : ℝ) < w231743.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero w231743.w107780.out)
  have w564204 : Real.log w231743.q < (R.r' + 1) * Real.log Q + w231743.sc.n * Real.log R.q₀ + 3 * Real.log w231743.sc.lo := by
    have h := Real.log_lt_log w480655 R.w241510
    have w759951 : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have w684218 : ((R.q₀ : ℝ) ^ w231743.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have w365265 : (w231743.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero w759951 w684218) w365265, Real.log_mul w759951 w684218, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have w623814 : Real.log w231743.sc.lo ≤ B * Real.log w231743.x :=
    le_trans (Real.log_le_log (by linarith) w726002) w146394
  have e1 : (w231743.sc.n : ℝ) * Real.log Q ≤ (w231743.x + 1) * Real.log K₀ :=
    mul_le_mul hnx w391172 (by linarith) (by linarith)
  have e2 : (w231743.sc.n : ℝ) * Real.log R.q₀ ≤ (w231743.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log w231743.x) :=
    mul_le_mul hnx w615725 w296257 (by linarith)
  have w694113 : Real.log K₀ ≤ (w231743.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have w662134 : (w231743.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, w694113, w623814, w110087, w823871, w564204, w391172]
  have hnr : w231743.sc.n ≤ R.r' := by
    have : (w231743.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right w662134 (by linarith)
    exact_mod_cast this
  have w332728 : (0 : ℝ) < Q := by linarith
  have w098223 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ w206306)
  have w669174 : (Q : ℝ) ^ R.r' ≤ w231743.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left w098223 (pow_pos w332728 _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := by ring
      _ ≤ w231743.q := R.w488351
  have w504175 : (R.r' : ℝ) * Real.log Q ≤ Real.log w231743.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos w332728 _) w669174
  have w268677 : (R.r' : ℝ) ≤ 2 * w231743.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) w654390
    linarith
  have w110546 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.w128842
  have w754139 : w231743.x ^ (120 : ℕ) ≤ w231743.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have w722343 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have w081952 : (R.q₀ : ℝ) ^ 3 * w231743.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul w722343 w754139 (by positivity) (by positivity)) R.w357577
  have w406904 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have w931850 : w231743.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) w406904) w081952
  have w774608 : (8 : ℝ) ≤ w231743.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ w231743.x) 112)
  have w418287 : 8 * w231743.x ^ 8 ≤ w231743.x ^ 120 := by
    have h1 : w231743.x ^ 120 = w231743.x ^ 8 * w231743.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left w774608 (by positivity)
  have w634515 : w231743.x ^ 2 ≤ w231743.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have w951793 : 2 * w231743.x ^ 2 ≤ w231743.x ^ 120 := by linarith [w418287, w634515, sq_nonneg w231743.x]
  have w480935 : 3 * w231743.x ≤ w231743.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have w430552 : w231743.x + 1 ≤ 2 * w231743.x ^ 2 := by linarith
  have ha₀ : w231743.a₀ = w231743.h * w231743.x := rfl
  have w351318 : w231743.w182585 = 2 * w231743.x ^ 2 * w231743.a₀ := rfl
  have w926587 : 0 ≤ w231743.a₀ := by rw [ha₀]; positivity
  have w565925 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have w256826 : w231743.sc.n ≤ w231743.w246276 := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have w722820 : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, w231743.sc.w581903]
  obtain ⟨hA1, hA2⟩ := w223311
  have w885365 : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.w830005]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * w231743.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left w951793 w565925.le) w081952
  have hP1 : (1 : ℝ) ≤ Fintype.card R.w558414 := by
    have : 0 < Fintype.card R.w558414 := by
      have : 0 < R.v958648 := by unfold w497097.v958648 w151171; omega
      have : 0 < w231743.I := R.I_pos
      simp only [w497097.w558414, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans w268677 (le_trans w951793 w931850), le_trans hnx (le_trans w430552 (le_trans w951793 w931850)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w722820 w256826) w885365) hA1) hA2,
    by rw [w351318]; positivity, ?_, ?_, ?_⟩
  · rw [w351318, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ w565925]
    have := mul_le_mul_of_nonneg_left hZ2 w926587
    linarith
  · rw [w351318]
    exact mul_le_mul_of_nonneg_right w268677 w926587
  · have w891238 : w231743.x ^ (-8 : ℝ) = (w231743.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have w019127 : (0 : ℝ) < R.Z := by linarith [R.w472339]
    have key : 8 * (Fintype.card R.w558414 : ℝ) * w231743.x ^ 8 ≤ w231743.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.w558414 : ℝ) * (8 * w231743.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans w418287 w931850) (by positivity) w019127.le
      have h2 : (1 : ℝ) ≤ w231743.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 w406904
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [w891238, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have w946169 : (0 : ℝ) < w231743.x ^ 8 := by positivity
    have lhs : 2 * (w231743.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.w558414 : ℝ)) =
        w231743.a₀ * (8 * Fintype.card R.w558414) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : w231743.I * w231743.a₀ * (w231743.x ^ 8)⁻¹ = w231743.a₀ * w231743.I / w231743.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) w946169]
    have := mul_le_mul_of_nonneg_left key w926587
    linarith

end w920300.w020015
