module

public import P.M30363
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

namespace w920300.w983485

open Complex MeasureTheory Set

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w858434 (D : v478720 sh) (k : D.idx) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (D.v668546 k δ) := by
  have hf : Differentiable ℂ (D.fn k) := D.w112260 k
  have hd : Continuous (deriv (D.fn k)) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  have hz : Continuous fun t : ℝ => (1 / 2 + δ + t * I : ℂ) := by fun_prop
  have hw : D.v668546 k δ = fun t : ℝ => (deriv (D.fn k) (1 / 2 + δ + t * I) /
      D.fn k (1 / 2 + δ + t * I)).re := by
    funext t
    simp only [v478720.v668546, logDeriv_apply]
  rw [hw]
  refine Complex.continuous_re.comp ((hd.comp hz).div (hf.continuous.comp hz) fun t => ?_)
  refine D.w566979 k _ ?_
  simp
  linarith

theorem w329014 (c : ℝ) :
    Summable fun n : ℤ => Real.log (2 + |(n : ℝ)|) / (1 + ((n : ℝ) - c) ^ 2) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => 16 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)))
    ((Real.summable_abs_int_rpow (by norm_num)).mul_left 16) ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (-(⌈2 * |c|⌉ + 2)) (⌈2 * |c|⌉ + 2)).subset fun n hn => ?_
  by_contra hI
  apply hn
  have hc0 : 0 ≤ ⌈2 * |c|⌉ := Int.ceil_nonneg (by positivity)
  have hM : ⌈2 * |c|⌉ + 2 < |n| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hI
    rcases hI with h | h
    · rw [abs_of_neg (show n < 0 by omega)]; omega
    · rw [abs_of_pos (show 0 < n by omega)]; omega
  set x : ℝ := (n : ℝ)
  set y : ℝ := |x|
  have w167360 : ((⌈2 * |c|⌉ + 2 : ℤ) : ℝ) < y := by
    have : ((⌈2 * |c|⌉ + 2 : ℤ) : ℝ) < ((|n| : ℤ) : ℝ) := by exact_mod_cast hM
    simpa [y, x, Int.cast_abs] using this
  have hceil : 2 * |c| ≤ (⌈2 * |c|⌉ : ℝ) := Int.le_ceil _
  push_cast at w167360
  have hy2 : 2 ≤ y := by linarith [abs_nonneg c]
  have hyc : 2 * |c| ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have w463900 : Real.log (2 + y) ≤ 4 * y ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := 2 + y) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (2 + y) ^ (1 / 2 : ℝ) ≤ (2 * y) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (2 * y) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hy0.le
    have h4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h4
    have h5 : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
    have w911673 : (2 + y) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + y) ^ (1 / 2 : ℝ) := by ring
    rw [w911673] at h1
    nlinarith
  have hsq : y ^ 2 / 4 ≤ (x - c) ^ 2 := by
    have h1 : |x| - |c| ≤ |x - c| := abs_sub_abs_le_abs_sub x c
    have h2 : y / 2 ≤ |x - c| := by linarith
    have h3 : (y / 2) ^ 2 ≤ |x - c| ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    rw [sq_abs] at h3
    nlinarith
  have hp : 0 ≤ y ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hy0.le _
  have w462571 : y ^ (-(3 / 2 : ℝ)) * y ^ 2 = y ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
    norm_num
  have hden : 0 < 1 + (x - c) ^ 2 := by positivity
  have hnum : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hden.le), div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hsq hp]

theorem w443946 (D : v478720 sh) (c : ℝ) : ∃ C : ℝ, ∀ (k : D.idx) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨C0, w819175, -⟩ := D.w157998
  have w463900 : ∀ n : ℤ, 0 ≤ Real.log (2 + |(n : ℝ)|) :=
    fun n => Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])
  have ha0 : ∀ n : ℤ,
      0 ≤ 3 * max C0 0 * (Real.log (2 + |(n : ℝ)|) / (1 + ((n : ℝ) - c) ^ 2)) :=
    fun n => mul_nonneg (by positivity) (div_nonneg (w463900 n) (by positivity))
  have hsum := (w329014 c).mul_left (3 * max C0 0)
  refine ⟨∑' n : ℤ, 3 * max C0 0 * (Real.log (2 + |(n : ℝ)|) / (1 + ((n : ℝ) - c) ^ 2)),
    fun k δ hδ hδ1 => ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
  have hcont : Continuous fun t => |D.v668546 k δ t| := (w858434 D k hδ).abs
  calc ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2))
      = ∫⁻ t in ⋃ n : ℤ, Ioc (n : ℝ) (n + 1),
          ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2)) := by
        rw [iUnion_Ioc_intCast, Measure.restrict_univ]
    _ ≤ ∑' n : ℤ, ∫⁻ t in Ioc (n : ℝ) (n + 1),
          ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2)) :=
        lintegral_iUnion_le _ _
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => ?_
  have hq : 0 ≤ 3 / (1 + ((n : ℝ) - c) ^ 2) := by positivity
  have w167635 : ∀ t ∈ Ioc (n : ℝ) (n + 1),
      ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2)) ≤
        ENNReal.ofReal (3 / (1 + ((n : ℝ) - c) ^ 2)) * ENNReal.ofReal |D.v668546 k δ t| := by
    intro t ht
    rw [← ENNReal.ofReal_mul hq]
    apply ENNReal.ofReal_le_ofReal
    have key : 1 / (1 + (t - c) ^ 2) ≤ 3 / (1 + ((n : ℝ) - c) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((t - c) + (t - n)), ht.1, ht.2,
        mul_nonneg (sub_nonneg.2 ht.1.le) (sub_nonneg.2 ht.2)]
    calc |D.v668546 k δ t| / (1 + (t - c) ^ 2)
        = |D.v668546 k δ t| * (1 / (1 + (t - c) ^ 2)) := by ring
      _ ≤ |D.v668546 k δ t| * (3 / (1 + ((n : ℝ) - c) ^ 2)) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = 3 / (1 + ((n : ℝ) - c) ^ 2) * |D.v668546 k δ t| := by ring
  calc ∫⁻ t in Ioc (n : ℝ) (n + 1), ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2))
      ≤ ∫⁻ t in Ioc (n : ℝ) (n + 1),
          ENNReal.ofReal (3 / (1 + ((n : ℝ) - c) ^ 2)) * ENNReal.ofReal |D.v668546 k δ t| :=
        setLIntegral_mono' measurableSet_Ioc w167635
    _ = ENNReal.ofReal (3 / (1 + ((n : ℝ) - c) ^ 2)) *
          ∫⁻ t in Ioc (n : ℝ) (n + 1), ENNReal.ofReal |D.v668546 k δ t| :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (3 / (1 + ((n : ℝ) - c) ^ 2)) *
          ENNReal.ofReal (∫ t in (n : ℝ)..(n + 1), |D.v668546 k δ t|) := by
        rw [intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun t => abs_nonneg _)]
    _ ≤ ENNReal.ofReal (3 / (1 + ((n : ℝ) - c) ^ 2)) *
          ENNReal.ofReal (max C0 0 * Real.log (2 + |(n : ℝ)|)) := by
        gcongr
        exact (w819175 k δ n hδ hδ1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (w463900 n))
    _ = ENNReal.ofReal
          (3 * max C0 0 * (Real.log (2 + |(n : ℝ)|) / (1 + ((n : ℝ) - c) ^ 2))) := by
        rw [← ENNReal.ofReal_mul hq]
        congr 1
        ring

end w920300.w983485
