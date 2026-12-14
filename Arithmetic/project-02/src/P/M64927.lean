import Mathlib

open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.w643926.w582178

private theorem w388830 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem w205161 {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem w930839 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := w388830 hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem w187280 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have w038255 : ‖t‖ < 1 := by linarith
  have hS := w388830 hc hs1
  have hT := w388830 hc w038255
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have w969259 : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have w220495 : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ w220495).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem w228786 {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (w333658 : ∀ n < -(k : ℤ), z.coeff n = 0)
    (w922698 : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [w205161 w333658 hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := w930839 (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => w922698 _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem w345241 {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (w333658 : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (w922698 : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (w846707 : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set w093081 : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with w924030
  set w684624 : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have w373653 : ∀ j, ‖w093081 j‖ ≤ 1 := fun j => hy1 _
  have w752668 : ∀ j, ‖w684624 j‖ ≤ 1 := fun j => w922698 _
  have w927315 : w093081 0 = 1 := by simp [w924030, hy]
  have w016183 : w684624 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [w205161 hy0 hs0, w205161 hy0 w846707, w205161 w333658 hs0,
    w205161 w333658 w846707] at h
  set w056195 := ∑' k : ℕ, w093081 k * s ^ k
  set w844017 := ∑' k : ℕ, w093081 k * t ^ k
  set w381933 := ∑' k : ℕ, w684624 k * s ^ k
  set w182391 := ∑' k : ℕ, w684624 k * t ^ k
  have w240261 : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have w285409 : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ w846707]; congr 1; push_cast; ring
  rw [w240261, w285409] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have w573381 : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ w846707
  have key : s * w056195 * w182391 = t * w844017 * w381933 := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * w056195 * w182391 - t * w844017 * w381933) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu w573381)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have w740289 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have w747348 : ‖w056195 - 1‖ ≤ 1 / 19 := by
    have := w930839 w373653 (s := s) (by linarith); rw [w927315] at this
    exact this.trans (w740289 s hs')
  have w583709 : ‖w182391 - 1‖ ≤ 1 / 19 := by
    have := w930839 w752668 (s := t) (by linarith); rw [w016183] at this
    exact this.trans (w740289 t ht')
  have w462446 : ‖w381933 - 1‖ ≤ 1 / 19 := by
    have := w930839 w752668 (s := s) (by linarith); rw [w016183] at this
    exact this.trans (w740289 s hs')
  have l1 : ‖w844017 - w056195‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact w187280 w373653 hs' ht'
  have w079641 : ‖w381933 - w182391‖ ≤ 10 / 9 * ‖s - t‖ := w187280 w752668 hs' ht'
  have w791852 : 18 / 19 ≤ ‖w056195‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - w056195); simp at this
    rw [norm_sub_rev] at w747348; linarith [norm_sub_rev (1 : ℂ) w056195]
  have w957826 : ‖w056195‖ ≤ 20 / 19 := by
    have := norm_le_insert' w056195 1; simp at this; linarith
  have w350254 : 18 / 19 ≤ ‖w182391‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - w182391); simp at this
    linarith [norm_sub_rev (1 : ℂ) w182391]
  have w184038 : ‖w381933‖ ≤ 20 / 19 := by
    have := norm_le_insert' w381933 1; simp at this; linarith
  have w651116 : (s - t) * (w056195 * w182391) = t * ((w844017 - w056195) * w381933 + w056195 * (w381933 - w182391)) := by
    linear_combination key
  have hn := congrArg norm w651116
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(w844017 - w056195) * w381933 + w056195 * (w381933 - w182391)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖w844017 - w056195‖ * ‖w381933‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 w184038 (norm_nonneg _) (by positivity)
    have e2 : ‖w056195‖ * ‖w381933 - w182391‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul w957826 w079641 (norm_nonneg _) (by norm_num)
    linarith
  have w728137 : 18 / 19 * (18 / 19) ≤ ‖w056195‖ * ‖w182391‖ :=
    mul_le_mul w791852 w350254 (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖w056195‖ * ‖w182391‖) :=
          mul_le_mul_of_nonneg_left w728137 (norm_nonneg _)
      _ = ‖t‖ * ‖(w844017 - w056195) * w381933 + w056195 * (w381933 - w182391)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end w439130.w705092.w151119.w438592.w643926.w582178
