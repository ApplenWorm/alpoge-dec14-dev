import P.M20832

noncomputable section
namespace w439130.w906888.w735106
open NumberField Module
open w439130.E.w735106 (w093005 w885182 w455204)

namespace w821328

theorem w050999 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem w110082 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have w966046 : 0 < X := by nlinarith
  have h1 := w050999 X (2 * a) w966046 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem w103960 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have w966046 : 0 < X := by nlinarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log w190203 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := w110082 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem w154297 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ w836812 F) :
    Real.log (3 + v200100 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + v200100 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) := by
    unfold v200100
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have w463900 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + v200100 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) :=
        Real.log_le_log (by unfold v200100; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + w836812 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + w836812 F) := by linarith

end w821328

open w821328 in
theorem w825268 : w780754 := by
  intro hT F _ _ k Q' q J hk w513829 hq w768266
  obtain ⟨w262360, -, hB, hBc, -⟩ := hT F
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ w578897
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have w674354 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have w350689 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have w112085 : a ^ 2 ≤ J := w674354 ▸ (hB _).trans w513829
  have w632629 : 0 < J := by nlinarith
  have w890153 : ((w885182 k : ℕ) : ℝ) = 4 * k := by simp [w885182]
  have w121855 : ((w093005 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w093005]
  have w123109 : (w885182 k : ℝ) * J = 4 * k * J := by rw [w890153]
  have w422429 : J ≤ (w885182 k : ℝ) * J := by rw [w123109]; nlinarith
  have w284504 : 4 * a ^ 2 ≤ (w885182 k : ℝ) * J := by rw [w123109]; nlinarith
  have w094685 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have w137697 := w103960 a ((w885182 k : ℝ) * J) q (by nlinarith) w284504 hq w768266
  have w452990 : (w093005 k : ℝ) * (Q' + 1) = a / 10 := by rw [w121855, ha]; ring
  refine ⟨w632629, w094685, by rw [w452990]; exact w137697, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle w094685.le
        _ ≤ (w885182 k : ℝ) * J := w137697
        _ = 4 * k * J := w123109
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [w455204, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle w094685.le
      _ ≤ (w885182 k : ℝ) * J := w137697
  · have hr := w154297 F w262360
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [w674354, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have w463900 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have w728137 : 1 + Real.log (finrank ℚ F) + w836812 F ≤
        (1 + Real.log (finrank ℚ F) + w836812 F) := by nlinarith
    have w802026 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + w836812 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + v200100 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + w836812 F)) :=
          mul_le_mul_of_nonneg_left hr w307765
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + w836812 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + w836812 F) :=
          mul_le_mul w802026 w728137 hS (by positivity)
      _ ≤ v088870 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := w513829
      _ ≤ (w885182 k : ℝ) * J := w422429

end w439130.w906888.w735106
