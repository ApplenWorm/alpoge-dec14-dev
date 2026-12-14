module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace w883580.Field
namespace w275264

theorem w266981 {c R w283858 N : ℝ} {d Ω t q w962158 : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (w201026 : 1 ≤ w283858)
    (hN : 0 < N) (ht : c * w283858 ≤ t) (ht' : (t : ℝ) < c * w283858 + 1) (w714837 : 2 * t < Ω) (hq : 0 < q)
    (w547519 : 0 < w962158) :
    (d : ℝ) * ⌊c ^ 3 * R * w962158⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / w962158 +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * w962158 / q + R * ((Ω : ℝ) + w283858) / w962158 + w283858 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have w221876 : (0 : ℝ) < R := by linarith
  have w355498 : (0 : ℝ) < w283858 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have w194296 : (0 : ℝ) < w962158 := by exact_mod_cast w547519
  have w297601 : (2 : ℝ) * t < Ω := by exact_mod_cast w714837
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have w286259 : (0 : ℝ) < Ω := by linarith
  have w148024 : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have w009678 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have w377287 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have w014406 : 1 ≤ c * w283858 := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * w962158⌋₊ / q ≤ 10 * c ^ 5 * (R * w962158 / q) := by
    rw [show 10 * c ^ 5 * (R * w962158 / q) = 10 * c ^ 5 * (R * w962158) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * w962158⌋₊ : ℝ) ≤ c ^ 3 * R * w962158 := Nat.floor_le (by positivity)
    have w542852 : (0 : ℝ) < R * w962158 := mul_pos w221876 w194296
    calc (d : ℝ) * ⌊c ^ 3 * R * w962158⌋₊ ≤ c * (c ^ 3 * R * w962158) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * w962158) := by ring
      _ ≤ 10 * c ^ 5 * (R * w962158) := mul_le_mul_of_nonneg_right (by linarith) w542852.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / w962158 ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + w283858) / w962158) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + w283858) / w962158) = 10 * c ^ 5 * R * ((Ω : ℝ) + w283858) / w962158 by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * w283858) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) w286259.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * w283858) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * w283858)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * w283858) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + w283858) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (w283858 / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have w502249 : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have w304552 : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow w304552 d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := w502249.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * w283858 / Ω := by
      rw [le_div_iff₀ w286259]
      have hc1 : c * 1 ≤ c * (c * w283858) := mul_le_mul_of_nonneg_left w014406 hc0.le
      have hct : c * t ≤ c * (c * w283858 + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * w283858 := by nlinarith
    have hfin : 8 * c ^ 2 * w283858 / Ω ≤ 10 * c ^ 5 * (w283858 / Ω) := by
      rw [show 10 * c ^ 5 * (w283858 / Ω) = 10 * c ^ 5 * w283858 / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right w009678 w355498.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * w962158 / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + w283858) / w962158) +
        10 * c ^ 5 * (w283858 / Ω) := by linarith
    _ = _ := by ring

theorem w438355 {c R w283858 : ℝ} {Ω t q w962158 : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (w201026 : 1 ≤ w283858)
    (ht' : (t : ℝ) < c * w283858 + 1) (w976298 : 1 ≤ Ω) (w714837 : Ω ≤ 2 * t) (hq : 0 < q) (w547519 : 0 < w962158) :
    1 ≤ 10 * c ^ 5 * (R * w962158 / q + R * ((Ω : ℝ) + w283858) / w962158 + w283858 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have w355498 : (0 : ℝ) < w283858 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have w194296 : (0 : ℝ) < w962158 := by exact_mod_cast w547519
  have w286259 : (0 : ℝ) < Ω := by exact_mod_cast w976298
  have w492681 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast w714837
  have w014406 : 1 ≤ c * w283858 := by nlinarith
  have w377287 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have w150789 : c * w283858 ≤ c ^ 5 * w283858 := mul_le_mul_of_nonneg_right w377287 w355498.le
  have w576908 : (Ω : ℝ) ≤ 10 * c ^ 5 * w283858 := by linarith
  have w137697 : 1 ≤ 10 * c ^ 5 * (w283858 / Ω) := by
    rw [show 10 * c ^ 5 * (w283858 / Ω) = 10 * c ^ 5 * w283858 / Ω by ring, le_div_iff₀ w286259]
    linarith
  have hA : (0 : ℝ) ≤ R * w962158 / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + w283858) / w962158 := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (w283858 / Ω) := w137697
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end w275264
end w883580.Field
