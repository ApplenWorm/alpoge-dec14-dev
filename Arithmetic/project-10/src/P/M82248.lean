import P.M78262

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701
open w439130.w181769 (v080436 v594492 v066965 w485201)

private theorem w470457 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    v489123 η' - v489123 η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold v489123
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem w433810 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : v489123 η ≤ η := by
  have h := w470457 le_rfl h0 h1
  simpa [v489123] using h

section Bounds
variable [K : v080436] {n a : ℕ} {s : Sc}

private theorem w792905 [hn : w181769.w488775 (n : ℝ)] (h : v732368 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ v594492 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold v080436.T
  gcongr

private theorem w833325 [w181769.w488775 (n : ℝ)] (h : v732368 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ v594492 s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [w792905 h]

private theorem w737985 [w181769.w488775 (n : ℝ)] (h : v732368 n a s) : v594492 s ≤ s.J := by
  have ht : 1 ≤ v594492 s := by linarith [w833325 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have w789970 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : v594492 s ≤ s.lam := (le_self_pow₀ ht w789970).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.w093699; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem w266388 (h : 0 ≤ v594492 s) : (w226739 n a s : ℝ) = 8 * n * v594492 s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem w000542 (w513829 : 6 ≤ s.J) (k : ℕ) : 2 * (s.v115716 n 10 k : ℝ) * s.J ^ 45 ≤ s.v115716 n 10 (k + 1) := by
  simp only [Sc.v115716]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.v929462 n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.v929462]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.v929462 n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have w429335 : 6 ≤ s.J ^ 15 := w513829.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.v929462 n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.v929462 n 10 : ℝ) ^ k * s.v929462 n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.v929462 n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left w429335 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.v929462 n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.v929462 n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.v929462 n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.v929462 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.v929462 n 10 : ℝ) ^ k * s.v929462 n 10 := by linarith
    _ ≤ (s.v929462 n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem v022012 (w513829 : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.v115716, Nat.sub_zero]
  push_cast
  have hb : (s.v929462 n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.v929462] at *
    nlinarith
  have w055743 : (0 : ℝ) ≤ s.v929462 n 10 := Nat.cast_nonneg _
  have hp : (s.v929462 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ w055743 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left w513829 (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem w303729 : w794693 := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have w326185 := w833325 h
  have w038255 : 1 ≤ v594492 s := by linarith
  have w846707 : 0 < v594492 s := by linarith
  have w513829 := w737985 h
  have w497236 := w266388 (n := n) (a := a) (s := s) w846707.le
  have hpa : 1 ≤ v594492 s ^ (2 * a) := one_le_pow₀ w038255
  have w342257 : v594492 s ≤ v594492 s ^ 2 := le_self_pow₀ w038255 (by norm_num)
  have w707163 : 0 ≤ v066965 s := by unfold w439130.w181769.v066965; positivity
  have hinv : (v594492 s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ w846707 (by norm_num)]; linarith
  have w985724 : v066965 s ≤ 1 / 4 := by
    unfold w439130.w181769.v066965
    calc (v594492 s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 w846707.le) hinv 2
      _ = 1 / 4 := by norm_num
  have w974735 : n * (w311880 n a s - v066965 s) = w485201 s a ^ 2 / 4 := by
    rw [w311880, w497236]; unfold w439130.w181769.w485201; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ w311880 n a s - v066965 s := by
    rw [w311880, w497236]; simp only [add_sub_cancel_left]; positivity
  have w270717 : w485201 s a ^ 2 ≤ 1 := by
    unfold w439130.w181769.w485201
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have w500772 : w311880 n a s - v066965 s ≤ 1 / 4 := by
    have : n * (w311880 n a s - v066965 s) ≤ 1 / 4 := by rw [w974735]; linarith
    nlinarith
  have w143865 : (n : ℝ) * v066965 s ≤ 1 / 2 := by
    unfold w439130.w181769.v066965
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have w686919 : v594492 s * v874003 n a s = ((v594492 s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [v874003]; unfold w439130.w181769.w485201; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => w000542 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, w497236]; nlinarith
  · rw [w497236, w464261, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ v594492 s ^ 2 by linarith)
      (show (0 : ℝ) ≤ v594492 s ^ (2 * a) by positivity)]
  · have hl : v594492 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ w038255 h.exponent).trans h.ok.2.1
    have he : v594492 s ^ 6 = v874003 n a s ^ 3 * v594492 s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [v874003]; unfold w439130.w181769.w485201; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [v874003]; unfold w439130.w181769.w485201; positivity)
  · rw [w686919, Real.sqrt_sq (by positivity), w464261, ← pow_mul, ← mul_pow, mul_inv_cancel₀ w846707.ne', one_pow]
  · rw [← w974735]
    exact mul_le_mul_of_nonneg_left (w470457 w707163 (by linarith) (by linarith)) (by linarith)
  · have h1 := w433810 (η := w311880 n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := v022012 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.w361384 s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have w463900 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * v594492 s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM w463900
    have w724196 : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ v594492 s := by
      have := w792905 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * v594492 s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * v594492 s := by ring
      _ ≤ v594492 s * v594492 s := by gcongr
      _ = v594492 s ^ 2 := by ring

end w439130.E.w999802
