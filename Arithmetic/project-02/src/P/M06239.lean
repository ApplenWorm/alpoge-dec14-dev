import P.M51275
import P.M49625
import P.M24284

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

open w520994 in
theorem w560086 : w520994 := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := w192363 hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have w350689 : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le w350689 hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have w846707 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast w846707.ne'
  obtain ⟨z, hz⟩ := w758799 hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := w776872 hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg w846707.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖w339964 (z i) - w339964 (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have w800715 : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w339964 (z i) - w339964 (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖w339964 (z i) - w339964 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ w846707
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => w339964 (z i), w027041 htc hz fun i j hij => ?_, w800715, ?_⟩
  · by_contra w713276
    have h0 : ‖w339964 (z i) - w339964 (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [w906538 fun i => w339964 (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm w713276, Finset.mem_univ j⟩) h0)] at w800715
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖w339964 (z i) - w339964 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ w846707
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right w846707.le w350689
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) w350689
      _ = t * (a * b * B * t) := by ring

end w439130.w705092.w564828
