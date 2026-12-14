import P.M49747

open Metric
open scoped LaurentSeries

namespace w439130.w705092.w738162

private lemma w312290 {s s' : ℂ} (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50)
    (j : ℕ) : ‖s ^ j - s' ^ j‖ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : ‖s' ^ j‖ ≤ (1 / 50 : ℝ) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' j
    have hsplit : s ^ (j + 1) - s' ^ (j + 1) = (s ^ j - s' ^ j) * s + s' ^ j * (s - s') := by ring
    calc ‖s ^ (j + 1) - s' ^ (j + 1)‖
        ≤ ‖s ^ j - s' ^ j‖ * ‖s‖ + ‖s' ^ j‖ * ‖s - s'‖ := by
          rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ * (1 / 50) + (1 / 50 : ℝ) ^ j * ‖s - s'‖ := by
          gcongr
      _ = 50 * (((j + 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ (j + 1)) * ‖s - s'‖ := by
          push_cast; ring

private lemma w406041 {p : ℕ → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) {s s' A A' : ℂ}
    (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50) (hA : HasSum (fun j => p j * s ^ j) A)
    (hA' : HasSum (fun j => p j * s' ^ j) A') : ‖A - A'‖ ≤ 2 * ‖s - s'‖ := by
  have w969259 : HasSum (fun j : ℕ => 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j))
      (50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 50)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left (50 * ‖s - s'‖)
  have hle := (hA.sub hA').norm_le_of_bounded w969259 fun j => by
    rw [← mul_sub, norm_mul]
    calc ‖p j‖ * ‖s ^ j - s' ^ j‖ ≤ 1 * (50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖) :=
          mul_le_mul (hp j) (w312290 hs hs' j) (norm_nonneg _) zero_le_one
      _ = 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j) := by ring
  have w107972 : 50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2) = 2500 / 2401 * ‖s - s'‖ := by
    ring
  have := norm_nonneg (s - s')
  linarith

private lemma w137306 {y : ℂ⸨X⸩} {k : ℕ} {t a : ℂ} (ht : t ≠ 0)
    (hy : ∀ n < -(k : ℤ), y.coeff n = 0) (h : HasSum (fun n : ℤ => y.coeff n * t ^ n) a) :
    HasSum (fun j : ℕ => y.coeff ((j : ℤ) - k) * t ^ j) (a * t ^ k) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun i j hij => by
    simpa using hij
  have w579418 : ∀ n ∉ Set.range (fun j : ℕ => (j : ℤ) - k), y.coeff n * t ^ n = 0 := by
    intro n hn
    have hlt : n < -(k : ℤ) := by
      by_contra w112245
      exact hn ⟨(n + k).toNat, by simp only; omega⟩
    simp [hy n hlt]
  have h' := ((hinj.hasSum_iff w579418).mpr h).mul_right (t ^ k)
  convert h' using 2 with j
  simp only [Function.comp_apply]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

private lemma w254365 (p : ℕ → ℂ) : HasSum (fun j => p j * (0 : ℂ) ^ j) (p 0) := by
  convert hasSum_single (f := fun j => p j * (0 : ℂ) ^ j) 0 (fun j hj => by simp [hj]) using 1
  simp

theorem w106657 : w098607 := by
  intro k y z s s' a b hy hz w072924 w925840 hst
  obtain ⟨⟨w316248, hs0⟩, hya, hzb⟩ := hst s (by simp)
  obtain ⟨⟨w336660, w782775⟩, w266925, w216154⟩ := hst s' (by simp)
  rw [mem_ball_zero_iff] at w316248 w336660
  have hs : ‖s‖ ≤ 1 / 50 := w316248.le
  have hs' : ‖s'‖ ≤ 1 / 50 := w336660.le
  have w936455 : s ≠ 0 := hs0
  have w522983 : s' ≠ 0 := w782775
  set P : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - k) with hP
  set Q : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - (k + 1 : ℕ)) with hQ
  have hPb : ∀ j, ‖P j‖ ≤ 1 := fun j => w072924 _
  have hQb : ∀ j, ‖Q j‖ ≤ 1 := fun j => w925840 _
  have hP0 : P 0 = 1 := by simpa [hP] using hy.1
  have w307765 : Q 0 = 1 := by simpa [hQ] using hz.1
  have w502759 := w137306 w936455 hy.2 hya
  have w010459 := w137306 w522983 hy.2 w266925
  have w796781 := w137306 w936455 hz.2 hzb
  have w644212 := w137306 w522983 hz.2 w216154
  have w333658 : ‖(0 : ℂ)‖ ≤ 1 / 50 := by norm_num
  have w305471 : ∀ {p : ℕ → ℂ} {u A : ℂ}, (∀ j, ‖p j‖ ≤ 1) → p 0 = 1 → ‖u‖ ≤ 1 / 50 →
      HasSum (fun j => p j * u ^ j) A → 24 / 25 ≤ ‖A‖ ∧ ‖A‖ ≤ 26 / 25 := by
    intro p u A hpb hp0 hu hA
    have h := w406041 hpb hu w333658 hA (w254365 p)
    rw [hp0, sub_zero] at h
    have h1 := norm_sub_norm_le A 1
    have h2 := norm_sub_norm_le 1 A
    rw [norm_sub_rev 1 A, norm_one] at h2
    rw [norm_one] at h1
    constructor <;> linarith
  obtain ⟨w972640, -⟩ := w305471 hPb hP0 hs w502759
  obtain ⟨-, w397861⟩ := w305471 hPb hP0 hs' w010459
  obtain ⟨w268281, w847971⟩ := w305471 hQb w307765 hs' w644212
  have w879496 := w406041 hPb hs hs' w502759 w010459
  have w522437 := w406041 hQb hs hs' w796781 w644212
  have key : (s - s') * (a * s ^ k) * (b * s' ^ (k + 1)) =
      -(s' * ((a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
        a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1)))) := by
    ring
  have hnorm : ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ = ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) *
      (b * s' ^ (k + 1)) - a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ := by
    rw [← norm_mul (s - s'), ← norm_mul ((s - s') * (a * s ^ k)), key, norm_neg, norm_mul s']
  have w974735 : ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
      a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ ≤
      1 / 50 * (2 * ‖s - s'‖ * (26 / 25) + 26 / 25 * (2 * ‖s - s'‖)) := by
    refine mul_le_mul hs' ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    rw [norm_mul (a * s ^ k - a * s' ^ k), norm_mul (a * s' ^ k)]
    gcongr
  have hlo : ‖s - s'‖ * (24 / 25) * (24 / 25) ≤ ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ := by
    gcongr
  have he := norm_nonneg (s - s')
  have w579418 : ‖s - s'‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp w579418)

end w439130.w705092.w738162
