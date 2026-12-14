module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

namespace w920300.Filter.w166840

open MeasureTheory Set _root_.Filter Topology

private theorem w054012 (φ : ℝ → ℝ) (a : ℝ) (hφ : AntitoneOn φ (Ici a))
    (h0 : ∀ x, 0 ≤ φ x) (hi : IntegrableOn φ (Ioi a)) :
    Summable (fun k : ℕ => φ (a + k)) ∧
      (∫ x in Ioi a, φ x) ≤ ∑' k : ℕ, φ (a + k) ∧
      ∑' k : ℕ, φ (a + k) ≤ φ a + ∫ x in Ioi a, φ x := by
  have hmono : ∀ n : ℕ, AntitoneOn φ (Icc a (a + n)) := fun n => hφ.mono (fun x hx => hx.1)
  have w071033 : ∀ n : ℕ, ∫ x in a..a + n, φ x ≤ ∫ x in Ioi a, φ x := by
    intro n
    rw [← intervalIntegral.integral_interval_add_Ioi hi
      (hi.mono_set (Ioi_subset_Ioi (le_add_of_nonneg_right (Nat.cast_nonneg n))))]
    have : 0 ≤ ∫ x in Ioi (a + n), φ x := setIntegral_nonneg measurableSet_Ioi (fun x _ => h0 x)
    linarith
  have hg : Summable (fun k : ℕ => φ (a + ((k + 1 : ℕ) : ℝ))) :=
    summable_of_sum_range_le (fun _ => h0 _)
      (fun n => (AntitoneOn.sum_le_integral (hmono n)).trans (w071033 n))
  have w053551 : ∑' k : ℕ, φ (a + ((k + 1 : ℕ) : ℝ)) ≤ ∫ x in Ioi a, φ x :=
    Real.tsum_le_of_sum_range_le (fun _ => h0 _)
      (fun n => (AntitoneOn.sum_le_integral (hmono n)).trans (w071033 n))
  have hs : Summable (fun k : ℕ => φ (a + k)) :=
    (summable_nat_add_iff 1).mp hg
  refine ⟨hs, ?_, ?_⟩
  · have hT : Tendsto (fun n : ℕ => ∫ x in a..a + n, φ x) atTop (𝓝 (∫ x in Ioi a, φ x)) :=
      intervalIntegral_tendsto_integral_Ioi a hi
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    exact le_of_tendsto' hT (fun n => (AntitoneOn.integral_le_sum (hmono n)).trans
      (hs.sum_le_tsum _ (fun i _ => h0 _)))
  · rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, add_zero]
    linarith

theorem w219174 (σ c : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℤ => Real.exp (-((n : ℝ) - c) ^ 2 / (2 * σ ^ 2))) ∧
      |∑' n : ℤ, Real.exp (-((n : ℝ) - c) ^ 2 / (2 * σ ^ 2)) - σ * Real.sqrt (2 * Real.pi)| ≤ 1 := by
  set f : ℝ → ℝ := fun x => Real.exp (-(x - c) ^ 2 / (2 * σ ^ 2)) with hf
  have hpos : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  have w399561 : ∀ x, f x ≤ 1 := by
    intro x
    rw [hf, Real.exp_le_one_iff]
    have : 0 ≤ (x - c) ^ 2 / (2 * σ ^ 2) := by positivity
    rw [neg_div]; linarith
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hfeq : f = fun x => Real.exp (-(1 / (2 * σ ^ 2)) * (x - c) ^ 2) := by
    funext x; simp only [hf]; congr 1; ring
  have hint : Integrable f := by
    rw [hfeq]; exact (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have hG : ∫ x, f x = σ * Real.sqrt (2 * Real.pi) := by
    rw [hfeq, integral_sub_right_eq_self (fun x => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) c,
      integral_gaussian]
    have : Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hanti : AntitoneOn f (Ici c) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    have h2 : (x - c) ^ 2 ≤ (y - c) ^ 2 := by nlinarith
    simp only [hf]
    gcongr
  have hmono : MonotoneOn f (Iic c) := by
    intro x hx y hy hxy
    simp only [mem_Iic] at hx hy
    have h2 : (y - c) ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    simp only [hf]
    gcongr
  set m : ℝ := (⌊c⌋ : ℝ) with hm
  have w171211 : m ≤ c := Int.floor_le c
  have w672386 : c ≤ m + 1 := (Int.lt_floor_add_one c).le
  have hR := w054012 f (m + 1) (hanti.mono (fun x hx => le_trans w672386 hx)) hpos
    hint.integrableOn
  have w394517 : AntitoneOn (fun x => f (-x)) (Ici (-m)) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    exact hmono (show -y ≤ c by linarith)
      (show -x ≤ c by linarith) (by linarith)
  have hL := w054012 (fun x => f (-x)) (-m) w394517 (fun x => hpos _)
    hint.comp_neg.integrableOn
  simp only [neg_neg, integral_comp_neg_Ioi] at hL
  set w097933 := ∑' k : ℕ, f (m + 1 + k)
  set SL := ∑' k : ℕ, f (-(-m + k))
  have hsum : HasSum (fun n : ℤ => f n) (w097933 + SL) := by
    have h1 : HasSum (fun k : ℕ => f (((k : ℤ) + (⌊c⌋ + 1) : ℤ) : ℝ)) w097933 := by
      convert hR.1.hasSum using 2 with k
      push_cast; rw [hm]; ring_nf
    have h2 : HasSum (fun k : ℕ => f (((-((k : ℤ) + 1)) + (⌊c⌋ + 1) : ℤ) : ℝ)) SL := by
      convert hL.1.hasSum using 2 with k
      push_cast; rw [hm]; ring_nf
    have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => f ((n + (⌊c⌋ + 1) : ℤ) : ℝ)) h1 h2
    exact (Equiv.addRight (⌊c⌋ + 1)).hasSum_iff.mp h3
  refine ⟨hsum.summable, ?_⟩
  show |∑' n : ℤ, f n - σ * Real.sqrt (2 * Real.pi)| ≤ 1
  rw [hsum.tsum_eq, ← hG]
  have w513829 := intervalIntegral.integral_interval_add_Ioi hint.integrableOn hint.integrableOn
    (a := m) (b := m + 1)
  have hT := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := m)
  set J := ∫ x in m..m + 1, f x
  have hii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hcont.intervalIntegrable a b
  have hJ1 : J ≤ 1 := by
    have := intervalIntegral.integral_mono_on (by linarith : m ≤ m + 1) (hii m (m + 1))
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => w399561 x)
    simpa using this
  have w112085 : (c - m) * f m ≤ ∫ x in m..c, f x := by
    have := intervalIntegral.integral_mono_on w171211 (intervalIntegrable_const (c := f m)) (hii m c)
      (fun x hx => hmono (show m ≤ c from w171211) (show x ≤ c from hx.2) hx.1)
    simpa using this
  have w531709 : (m + 1 - c) * f (m + 1) ≤ ∫ x in c..m + 1, f x := by
    have := intervalIntegral.integral_mono_on w672386 (intervalIntegrable_const (c := f (m + 1)))
      (hii c (m + 1)) (fun x hx => hanti (show c ≤ x from hx.1) (show c ≤ m + 1 from w672386) hx.2)
    simpa using this
  have w845436 : J = (∫ x in m..c, f x) + ∫ x in c..m + 1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hii m c) (hii c (m + 1))).symm
  have hp1 : (1 - (c - m)) * f m ≤ 1 - (c - m) :=
    mul_le_of_le_one_right (by linarith) (w399561 m)
  have hp2 : (c - m) * f (m + 1) ≤ c - m := mul_le_of_le_one_right (by linarith) (w399561 (m + 1))
  obtain ⟨-, hR1, w043364⟩ := hR
  obtain ⟨-, w831488, hL2⟩ := hL
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

end w920300.Filter.w166840
