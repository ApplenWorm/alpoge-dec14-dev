import Mathlib
import P.M33870
import P.M62015
import P.M58424
import P.M07229
import P.M56407
import P.M45165
import P.M73259
import P.M08826
import P.M89338

namespace v648205
namespace w122608

open Complex

private noncomputable def w685961 (l n t : ℝ) : ℝ :=
  √t * (l * (4 / 25 * Real.log t + 5 / 2) +
        n * (Real.log t ^ 2 / 25 + 3 / 10 * Real.log t + 13 / 2) + 6) +
      (l + n + 1) * (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) +
      n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t)

private lemma w503242 (f : ℝ → ℝ) (c y : ℝ) (w924030 : c ≤ y)
    (hf : ∀ t, c ≤ t → t ≤ y → ContinuousAt f t) :
    IntervalIntegrable f MeasureTheory.volume c y := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le w924030] at ht
  exact (hf t ht.1 ht.2).continuousWithinAt

private lemma w433698 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w539633 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k) (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ∧
      ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤
        n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun k _ => (hb k).1, ?_⟩
  have h1 := w521162 t ht
  rw [← Finset.sum_sub_distrib] at h1
  calc ∑ k ∈ Finset.Iic ⌊t⌋₊, (b k - a k * Real.log k)
      ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, n * (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k.Prime
        · simp only [hk, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hk, w539633 k hk]; simp
        · simp only [hk, ite_false, sub_zero]; exact (hb k).2
    _ = n * ∑ k ∈ Finset.Iic ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

private lemma w009841 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w539633 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ w863520 l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ w685961 l n t := by
  obtain ⟨h0, h1⟩ := w433698 a b n hn hb w539633 t (by linarith)
  have h2 := hψ t ht
  have h3 := w864728 l n 1 t hl (by linarith) zero_le_one ht
  rw [abs_le] at h2 ⊢
  unfold w685961
  constructor <;> nlinarith

private lemma w495166 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w946843 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 1 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t := by
  have h0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (Real.log_natCast_nonneg k)
  have h1 : ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k :=
    Finset.sum_le_sum fun k _ => by linarith [(hb k).1]
  have h2 : ∑ k ∈ Finset.Iic ⌊t⌋₊, b k ≤
      n * ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => w946843 k
  have h3 := w595549 t ht
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ n by linarith)
  rw [abs_le]; constructor <;> nlinarith

private lemma w979177 (l n t s L r : ℝ) (hs : 0 < s) (hst : s * s = t) (hL : 0 < L) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * (t * r) * L)) /
        (t * L ^ 2) =
      n / 25 * (1 / s) + (4 / 25 * l + 3 / 10 * n) * (1 / (s * L)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (s * L ^ 2)) + 2 * n * (r / L) +
        (l + n + 1) * ((L ^ 2 / 50 + 16 / 5 * L + 20) / (t * L ^ 2)) := by
  subst hst
  field_simp
  ring

private lemma w935448 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w946843 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 2 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      3 * n * (1 / Real.log t ^ 2) := by
  have w846707 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ w846707.ne', one_div]
  rw [← hft, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t :=
        w495166 a b n hn ha hb w946843 t (by linarith)
    _ = 3 * n * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) := by field_simp

private lemma w813585 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w539633 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ w863520 l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
  have w846707 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hs : 0 < √t := Real.sqrt_pos.mpr w846707
  have hsq : √t * √t = t := Real.mul_self_sqrt w846707.le
  have hr : t ^ (1 / 3 : ℝ) = t * t ^ (-(2 / 3) : ℝ) := by
    rw [show (1 / 3 : ℝ) = 1 + (-(2 / 3)) by norm_num, Real.rpow_add w846707, Real.rpow_one]
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ w846707.ne', one_div]
  have hX : 0 ≤ 1 / (√t * Real.log t ^ 2) := by positivity
  have w755849 := mul_nonneg (show 0 ≤ n by linarith) hX
  rw [← hft, abs_div, abs_of_pos hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| / (t * Real.log t ^ 2)
      ≤ w685961 l n t / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (w009841 a b l n hl hn hb w539633 hψ t ht) hden.le
    _ = n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
      unfold w685961
      rw [hr]
      exact w979177 l n t (√t) (Real.log t) (t ^ (-(2 / 3) : ℝ)) hs hsq hL
    _ ≤ _ := by nlinarith

theorem w773737 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (w350689 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w539633 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (w946843 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ w863520 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 16 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - w670450 x| ≤ w734277 l n x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have w143865 : 0 ≤ n := by linarith
  have w328808 : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hint, hsum⟩ := Core.w656138.w261057 a ha0 w350689 x hx2
  have w467514 := Core.w656138.w385859 x hx2
  have hinv : ∀ y : ℝ, 2 ≤ y →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y := by
    intro y hy
    apply w503242 _ 2 y hy
    intro t ht _
    have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop (disch := first | assumption | exact pow_ne_zero _ hL | (intro h; linarith))
  have hf : IntervalIntegrable (fun t : ℝ => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) /
      (t * Real.log t ^ 2) - 1 / Real.log t ^ 2) MeasureTheory.volume 2 x := hint.sub (hinv x hx2)
  have w759487 : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k - w670450 x =
      (∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
        (∫ t in (2 : ℝ)..x, ((∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
          1 / Real.log t ^ 2)) + 2 / Real.log 2 := by
    rw [hsum, w467514, intervalIntegral.integral_sub hint (hinv x hx2)]; ring
  rw [w759487]
  set F : ℝ → ℝ := fun t => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
    1 / Real.log t ^ 2 with w517647
  have hA : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| ≤
      w685961 l n x / Real.log x := by
    rw [abs_div, abs_of_pos w328808]
    exact div_le_div_of_nonneg_right (w009841 a b l n hl hn hb w539633 hψ x hx) w328808.le
  have hc : |2 / Real.log 2| ≤ 3 := by
    have h2 := Real.log_two_gt_d9
    have h2p : 0 < Real.log 2 := by linarith
    rw [abs_of_pos (by positivity), div_le_iff₀ h2p]
    linarith
  have w255330 : Set.uIcc (2 : ℝ) 16 ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc le_rfl hx
  have w804401 : Set.uIcc (16 : ℝ) x ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have h1 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 2 16 := hf.abs.mono_set w255330
  have h2 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 16 x := hf.abs.mono_set w804401
  have hI1 : ∫ t in (2 : ℝ)..16, |F t| ≤ 33 * n := by
    calc ∫ t in (2 : ℝ)..16, |F t| ≤ ∫ t in (2 : ℝ)..16, 3 * n * (1 / Real.log t ^ 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num) h1 ((hinv 16 (by norm_num)).const_mul _)
          intro t ht
          exact w935448 a b n hn ha hb w946843 t ht.1
      _ = 3 * n * ∫ t in (2 : ℝ)..16, 1 / Real.log t ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * n * 11 :=
          mul_le_mul_of_nonneg_left w898656 (by positivity)
      _ = 33 * n := by ring
  have hI2 : ∫ t in (16 : ℝ)..x, |F t| ≤
      n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16) := by
    have hS : ∫ t in (16 : ℝ)..x, (n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) =
        n / 25 * (∫ t in (16 : ℝ)..x, 1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t ^ 2)) +
          2 * n * (∫ t in (16 : ℝ)..x, t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * (∫ t in (16 : ℝ)..x, (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2)) := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const_mul]
      all_goals
        apply w503242 _ 16 x hx
        intro t ht _
        have w846707 : t ≠ 0 := by intro h; linarith
        have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
        have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
        have w654439 : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
        have w329056 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero w846707 hL2
        fun_prop (disch := first | assumption | exact Or.inl w846707)
    have w007513 : IntervalIntegrable (fun t : ℝ => n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) MeasureTheory.volume 16 x := by
      apply w503242 _ 16 x hx
      intro t ht _
      have w846707 : t ≠ 0 := by intro h; linarith
      have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
      have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
      have w654439 : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
      have w329056 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero w846707 hL2
      fun_prop (disch := first | assumption | exact Or.inl w846707)
    have hmono := intervalIntegral.integral_mono_on hx h2 w007513
      (fun t ht => w813585 a b l n hl hn hb w539633 hψ t ht.1)
    rw [hS] at hmono
    have w747348 : ∫ t in (16 : ℝ)..x, 1 / √t ≤ 2 * √x := by
      have h := Core.w656138.w093607 x hx2
      have ia : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 2 16 := by
        apply w503242 _ 2 16 (by norm_num)
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have ib : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 16 x := by
        apply w503242 _ 16 x hx
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have hnn : 0 ≤ ∫ t in (2 : ℝ)..16, 1 / √t :=
        intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by positivity)
      rw [← intervalIntegral.integral_add_adjacent_intervals ia ib] at h
      linarith
    have w583709 := w173014 x hx
    have w462446 := w804343 x hx
    have w810668 := w971054 x hx
    have w623347 := w795692 x hx
    have c1 := mul_le_mul_of_nonneg_left w747348 (show 0 ≤ n / 25 by linarith)
    have c2 := mul_le_mul_of_nonneg_left w583709 (show 0 ≤ 4 / 25 * l + 3 / 10 * n by linarith)
    have w915672 := mul_le_mul_of_nonneg_left w462446 (show 0 ≤ 5 / 2 * l + 8 * n + 6 by linarith)
    have w905775 := mul_le_mul_of_nonneg_left w810668 (show 0 ≤ 2 * n by linarith)
    have w383179 := mul_le_mul_of_nonneg_left w623347 (show 0 ≤ l + n + 1 by linarith)
    linarith
  have hI : |∫ t in (2 : ℝ)..x, F t| ≤ 33 * n + (n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16)) := by
    calc |∫ t in (2 : ℝ)..x, F t| ≤ ∫ t in (2 : ℝ)..x, |F t| :=
          intervalIntegral.abs_integral_le_integral_abs hx2
      _ = (∫ t in (2 : ℝ)..16, |F t|) + ∫ t in (16 : ℝ)..x, |F t| :=
          (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      _ ≤ _ := add_le_add hI1 hI2
  have w473723 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have w911673 : 2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) ≤ 11 / 5 * n * x ^ (1 / 3 : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have w306891 : 0 < Real.log 16 := by rw [w473723]; linarith
    have hq : 3 / Real.log 16 ≤ 11 / 10 := by
      rw [div_le_iff₀ w306891, w473723]; linarith
    have hxq : 0 ≤ n * x ^ (1 / 3 : ℝ) := mul_nonneg w143865 (by positivity)
    nlinarith
  have w631905 : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
      (∫ t in (2 : ℝ)..x, F t) + 2 / Real.log 2| ≤
      |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| +
        |∫ t in (2 : ℝ)..x, F t| + |2 / Real.log 2| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  unfold w734277
  unfold w685961 at hA
  linarith

end w122608
end v648205
