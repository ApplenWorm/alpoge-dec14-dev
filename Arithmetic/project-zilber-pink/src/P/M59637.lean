import Mathlib
import P.M33870
import P.M62015
import P.M07229

namespace v648205
namespace w122608

open Complex

private lemma w761796 (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (w831488 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (w846707 : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (w671926 : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have w445726 : 0 < L := by linarith
  have w541066 : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have w169742 : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ w445726.ne'
  have w284538 : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ w541066.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr w445726.le
  have w532320 : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr w541066.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left w831488 hm0, w169742]
  have w578897 : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK w532320, w284538]
  have w304552 : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have w053627 : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [w578897, w532320]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, w169742, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, w169742, mul_one]
  have w287759 : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have w554925 : u * L * m = u := by rw [mul_assoc, w169742, mul_one]
  have w207706 := mul_le_mul_of_nonneg_left hm1 hs0
  have w816711 := mul_le_mul_of_nonneg_left w304552 hs0
  have w337210 := mul_le_mul_of_nonneg_left w578897 w846707
  have w182488 := mul_le_mul_of_nonneg_left w053627 w846707
  have w075745 := mul_le_mul_of_nonneg_left w578897 w445726.le
  have w885901 := mul_le_mul_of_nonneg_left w831488 hs0
  have w038255 : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have w731638 : 0 ≤ t * k := mul_nonneg w846707 w532320
  have w969539 : 0 ≤ t * k ^ 2 := mul_nonneg w846707 (sq_nonneg k)
  obtain ⟨w056596, w144644⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨w915899, w177481⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, w819175⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have w283160 : w056596 ≤ 3 / 2 * s := by
    rw [w144644]; linarith
  have w791763 : w915899 + C0 ≤ 3 / 2 * s * L := by
    rw [w177481, w819175]; linarith
  have w277002 : 0 ≤ C0 := by
    rw [w819175]; linarith
  have w143865 : 0 ≤ n := by linarith
  have w087246 := mul_le_mul_of_nonneg_left w283160 hl
  have w105579 := mul_le_mul_of_nonneg_left w791763 w143865
  have w358612 := mul_le_mul_of_nonneg_right hn w277002
  calc _ = l * w056596 + n * w915899 + C0 := by rw [w144644, w177481, w819175, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [w087246, w105579, w358612]

theorem w490009 (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    w734277 l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have w203211 := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have w831488 : 7.95 ≤ Real.log x := by
    have w192644 : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have w846707 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have w188725 : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have w788170 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have w217079 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have w270896 : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log w217079] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have w262220 : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le w262220
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have w284176 : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have w671926 : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold w734277
  exact w761796 l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs w831488 hL2
    w846707 ht hu w284176 w671926 hA hB0 hB

end w122608
end v648205
