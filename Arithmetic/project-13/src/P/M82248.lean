import P.M78262
import P.M74285

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701
open w439130.w181769 (v080436 v594492 v066965)

private theorem w416847 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (w513829 : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : w478944 p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have w943276 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem w594794 {s : Sc} (hl : 2 ≤ s.lam) (w513829 : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.w900349 : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have w632629 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 w632629.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w632629]; nlinarith
  have hH := v724198.w882061 (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ w632629.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have w308795 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one w632629]; exact w513829
  rw [Sc.w900349, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : v080436] {n a : ℕ} {s : Sc}

private theorem w378803 [hn : w181769.w488775 (n : ℝ)] (h : v732368 n a s) :
    11 * (n : ℝ) + 4 ≤ v594492 s ∧ v594492 s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.v929462 n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in w181769.v620471, q s') : q s :=
      w181769.w412563.1 hq s h.ok
  refine ⟨ev (w181769.w028810 _ (w181769.w668024 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (w181769.w687751 768 2 (w181769.w056155 (by norm_num)) (w181769.v836415 (by intro _ _; omega))),
    (ev (w181769.w537993 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (w181769.w861565 1 2 (w181769.w056155 (by norm_num)) (w181769.v836415 (by intro _ _; omega)))

private theorem w582337 (h : v732368 n a s) (ht : 4 ≤ v594492 s) :
    0 < w311880 n a s ∧ w311880 n a s < 1 / 4 := by
  have w038255 : 1 ≤ v594492 s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have w462571 : v594492 s ^ 2 ≤ v594492 s ^ (2 * a) := pow_le_pow_right₀ w038255 (by linarith [h.accuracy])
  have w497236 : (w226739 n a s : ℝ) = 8 * n * v594492 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have w342257 : 16 ≤ v594492 s ^ 2 := by nlinarith
  have hA : 8 * v594492 s ^ 2 ≤ (w226739 n a s : ℝ) := by rw [w497236]; nlinarith
  have hq : 2 / (w226739 n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : v066965 s = (v594492 s ^ 2)⁻¹ := by rw [w181769.v066965, inv_pow]
  have w681963 : v066965 s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [w311880]; linarith

end Bounds

theorem w178210 : w826989 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, w326185, w513829, hbase⟩ := w378803 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have w404545 : 4 ≤ v594492 s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, w265392⟩ := w582337 h w404545
  have he : v066965 s = (v594492 s ^ 2)⁻¹ := by rw [w181769.v066965, inv_pow]
  have he0 : 0 < v066965 s := by rw [he]; positivity
  have w908112 : v066965 s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := w416847 hu0 w265392 hl w513829 hp1
  have w160814 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (w938979 (w311880 n a s) s.lam : ℝ) = s.lam * (2 - w311880 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (w999028 (w311880 n a s) s.lam : ℝ) = s.lam * (1 + w311880 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [w160814]
  refine ⟨⟨hP.w868376, ?_, ?_, ⟨?_, w404545, ?_⟩, w594794 hl w513829⟩, w416847 he0 w908112 hl w513829 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, w160814]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, w160814]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have w463900 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * v594492 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * v594492 s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * v594492 s) := by gcongr
      _ ≤ v594492 s ^ 2 := by nlinarith
  · nlinarith
  · have w652714 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.v115716, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ w652714 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.v929462 n 10 := hbase
      _ ≤ (s.v929462 n 10 : ℝ) + 2 := by linarith

end w439130.E.w999802

end

end

section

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

private theorem w792905 [hn : w181769.w488775 (n : ℝ)] (h : v732368 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    v594492 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold v080436.T
  gcongr

private theorem w833325 [w181769.w488775 (n : ℝ)] (h : v732368 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    v594492 s := by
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
private theorem w000542 (w513829 : 6 ≤ s.J) (k : ℕ) : 2 * (s.v115716 n 10 k : ℝ) * s.J ^ 45 ≤
    s.v115716 n 10 (k + 1) := by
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
  calc 2 * ((s.v929462 n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.v929462 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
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
  have hp : (s.v929462 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ w055743 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left w513829
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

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
  · rw [w686919, Real.sqrt_sq (by positivity), w464261, ← pow_mul, ← mul_pow, mul_inv_cancel₀ w846707.ne',
        one_pow]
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

end

end

noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701

theorem w200545 : w544833 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.v908891 h.2.1).v908891 hE
  have w277076 : DependsOn T (I : Set v642603) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have w517678 : DependsOn Z (I : Set v642603) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have w073611 : DependsOn (v908891 E T) (I : Set v642603) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', w215328, hσ⟩ := w070184 I ∅
  have w556512 : DependsOn (w205776 σ Z) (I' : Set v642603) := by
    simpa using hσ.v006956 (Finset.disjoint_empty_left _) (Z := Z) (by simpa using w517678)
  have w821279 : Disjoint I I' := (w215328.mono_right Finset.subset_union_left).symm
  have law : w294322 (v908891 T (w205776 σ Z)) (v908891 T Z) :=
    w063112.w083852 (w188743 w277076 w556512 w821279) h (fun _ => rfl)
      (w063112.w846984 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.v908891 (h.2.1.w205776 σ)) (h.1.v908891 h.2.1) law
  have hT : w205776 g T = T := congrArg (fun W ω => (W ω).1) hg
  have w512847 : w205776 g (w205776 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (w188743 w073611 w556512 w821279).w205776 g
  rwa [show w205776 g (v908891 E T) = v908891 (w205776 g E) (w205776 g T) from rfl, hT, w512847] at key

end w439130.E.w999802

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466 v767560

namespace w682060

variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n : ℕ} {lam η : ℝ}

theorem w263715 (S : w379801 w103826 n lam η) (r : w103826.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.v133105 y) ≤ e) : w248633 {v : S.W.M.F | dist r (S.v133105 v) ≤ e} := by
  have iso : Isometry S.v133105 := w322504.w483992 S.φ S.w553964
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [w318740 iso a b ht]
  have cn := w773463 (S.v133105 a) (S.v133105 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (w281695 (S.v133105 a) (S.v133105 b) t) ^ 2 ≤ e ^ 2 := by
    have w537118 := pow_le_pow_left₀ dist_nonneg ha 2
    have w582664 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.v133105 a) (S.v133105 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end w682060

theorem w368183 : w682060 := by
  intro p _ _ w103826 n lam η e Γ Δ S Z T y r w512847 hT hy h
  obtain ⟨I, hI⟩ := w512847
  obtain ⟨J, w513829⟩ := hT
  have one : dist r (S.v133105 y) ≤ e := by simpa using h 1 rfl
  exact w894829.w485007 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.w658189 w513829).mono Finset.subset_union_right)
    (w682060.w263715 S r one) fun g _ hg _ _ => h g hg

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w894829 w903466

private theorem w007543 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {z : W.M.F} (hz : v050344 Z z) (t : v810589 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.v062926 t.w368121).mono (w918754 A Z)
  have w001209 := hz.mono (w240671 A Z)
  have n := hy.w252960 D t.w947007
  have w971534 := hy.eqv.v062926 t.w947007
  exact ⟨by rw [(w408906 t.w638548 n w971534 fx w001209).2, w661912 (y D)],
    by rw [w661912 (x A), (w408906 t.w638548 n w971534 w001209 fx).2]⟩

private theorem w838914 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {z : W.M.F} {a : ℝ} (hz : v050344 Z z) (h : w838105 a x y) (t : v810589 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(w007543 hx hy hz (t.left Prod.fst)).1, (w007543 hx hy hz t).1]
  exact (w478103 _ _ _).trans (h _ _ t.w405995)

private theorem w024130 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : v050344 Z z) (h : w074979 b y Z f z) (t : v810589 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(w007543 hx hy hz (t.right f)).2, (w007543 hx hy hz t).2]
  exact (w478103 _ _ _).trans (h _ t.w947007 t.w160686)

theorem w659575 : w742529 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := w445927 hE hi
  have w154686 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : v050344 (v908891 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.v062926 (shift hE hi f).1).mono (w733382 (fun q : Γ × Δ => q.1 + f q.2) (v908891 E Z))
  have w001209 := hz.mono (w240671 E Z)
  rw [← (w408906 t.w638548 (hy.w252960 D t.w947007) (hy.eqv.v062926 t.w947007) ((w140289 _).1.box _ f₁ _ w001209)
    ((w140289 _).1.box _ ((hx.v062926 hE).mono (w918754 E Z)) _ w001209)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    w838914 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    w024130 hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    w838914 hx hy hz h (t.right f)
  have s₄ := w024130 hx hy hz h' t (x := x) (A := E)
  rw [w154686] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end w439130.E.w999802

end

end
