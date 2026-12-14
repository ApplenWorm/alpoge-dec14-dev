import P.M78262
import P.M32900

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
  have hH := v724198.w882061 (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ w632629.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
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
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in w181769.v620471, q s') : q s := w181769.w412563.1 hq s h.ok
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
        (pow_le_pow_right₀ w652714 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.v929462 n 10 := hbase
      _ ≤ (s.v929462 n 10 : ℝ) + 2 := by linarith

end w439130.E.w999802
