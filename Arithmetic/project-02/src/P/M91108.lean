import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w218905.v049081 {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : (a + 1) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_right ih ha
    simp only [pow_succ] at *
    push_cast
    nlinarith [show 0 ≤ ((r : ℝ) + 1) * (a + 1) ^ r by positivity]

theorem w751887 : w751329 := by
  intro w794211 r
  refine ⟨4 * 2 ^ r + 2, by positivity, fun G _ C w351783 l X w P hP N hN c hc he => ?_⟩
  have co := w.tov144735
  obtain ⟨ω, h0, h1, h2⟩ := w794211 G C w351783 r l X w P hP N hN c hc he
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (r * l P N / ω))
  rw [max_le_iff, div_le_iff₀ h0] at ha
  have ha0 : 0 < a := by exact_mod_cast ha.1
  have w350689 := ha.1
  obtain ⟨A, hA, k, hk, h3, h4⟩ := h1 (ω / (2 * a)) (by positivity)
  refine ⟨A, hA, k, hk, h3, ?_⟩
  have m1 := co.v891801 hA ha0
  have w066881 := co.v891801 hP hk
  have w894543 := co.v891801 hN hk
  have h5 := h2 _ (co.w947723 _ m1 _ w066881) _ w894543 ((a + 1) * k) (by positivity)
    (by convert co.w215139 h3 a using 1; module)
  have w911673 := w.lower _ m1 _ w066881
  have h7 := w.upper _ m1 _ w066881 _ w066881 _ w894543 a
    (by convert co.w215139 (co.w046127 _ h3 _ (co.sub w894543)) a using 1; module) (by simpa using co.zero)
  rw [w.hom A hA A hA a a ha0 ha0, w.hom A hA P hP a k ha0 hk] at w911673
  rw [w.hom A hA N hN a k ha0 hk, w.hom P hP N hN k k hk hk, ← pow_succ] at h7
  push_cast at h5
  rw [mul_pow] at h5
  have hK : (0 : ℝ) < k ^ (r + 1) := by positivity
  generalize (k : ℝ) ^ (r + 1) = K at *
  have w376869 : l (a • A + k • P) (k • N) - a ^ r * k * l A N ≤ (a + 1) ^ r * (ω * K) := by
    refine le_of_mul_le_mul_left (h7.trans ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show r * l P N ≤ (a + 1) * ω by linarith)
      (show (0 : ℝ) ≤ (a + 1) ^ r * K by positivity)]
  have w004267 : ((a : ℝ) + 1) ^ r ≤ 2 ^ r * a ^ r := by rw [← mul_pow]; gcongr; linarith
  have w754179 := mul_le_mul_of_nonneg_right (w218905.v049081 a.cast_nonneg r) (mul_pos h0 hK).le
  have w206190 : a * (ω * K) - ω * K / 2 ≤ a * l A A := by
    convert mul_le_mul_of_nonneg_left h4 a.cast_nonneg using 1
    field_simp
  have hW := mul_pos h0 hK
  rw [mul_left_comm] at h5
  generalize ω * K = W at *
  have h12 : W ≤ 2 * l A A := le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < a by positivity)
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp : (0 : ℝ) < a ^ r := by positivity
  have h13 : k * (l A P - l A N) ≤ (2 * 2 ^ r + 1) * W := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r + 1) * a ^ r by positivity)
    have e1 := mul_le_mul_of_nonneg_left w376869 (show (0 : ℝ) ≤ r + 1 by positivity)
    have e2 := mul_le_mul_of_nonneg_left w206190 hp.le
    have w694113 := mul_le_mul_of_nonneg_left w004267 (show (0 : ℝ) ≤ (r + 1) * W by positivity)
    have w033666 : 0 ≤ r * (a ^ r * W) := by positivity
    have w574061 := mul_pos hp hW
    rw [pow_succ (a : ℝ)] at w754179
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * 2 ^ r + 1 by positivity)]

end w439130.w034418.v610620
