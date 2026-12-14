module

public import P.M30363
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace w920300

namespace w998976

open Filter Topology

noncomputable def w938749 (n : ℤ) : ℝ := max (|(n : ℝ)| - 1) 0

noncomputable def term (ε : ℝ) (n : ℤ) : ℝ :=
  2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2) * Real.log (2 + |(n : ℝ)|)

noncomputable def w889665 (n : ℤ) : ℝ :=
  2 / (1 + w938749 n ^ 2) * Real.log (2 + |(n : ℝ)|)

theorem w861443 (n : ℤ) : 0 ≤ w938749 n := le_max_right _ _

theorem w068446 {n : ℤ} {t : ℝ} (ht : t ∈ Set.Ioc (n : ℝ) (n + 1)) : w938749 n ^ 2 ≤ t ^ 2 := by
  have h1 : |(n : ℝ)| - |t| ≤ 1 := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have h2 : w938749 n ≤ |t| := max_le (by linarith) (abs_nonneg t)
  calc w938749 n ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (w861443 n) h2 2
    _ = t ^ 2 := sq_abs t

theorem w306605 (n : ℤ) : 0 ≤ Real.log (2 + |(n : ℝ)|) :=
  Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])

theorem v504607 (ε : ℝ) (n : ℤ) : 0 ≤ term ε n :=
  mul_nonneg (by positivity) (w306605 n)

theorem w303200 (n : ℤ) : 0 ≤ w889665 n :=
  mul_nonneg (by positivity) (w306605 n)

theorem w955161 {ε : ℝ} (hε : ε ^ 2 ≤ 1) (n : ℤ) : term ε n ≤ w889665 n := by
  refine mul_le_mul_of_nonneg_right ?_ (w306605 n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (w938749 n), mul_nonneg (sq_nonneg ε) (sq_nonneg (w938749 n))]

theorem w293805 {x : ℝ} (hx : 1 ≤ x) :
    2 / (1 + (x - 1) ^ 2) * Real.log (2 + x) ≤ 40 * x ^ (-(3 / 2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs0 : 0 < √x := Real.sqrt_pos.mpr hx0
  have w463900 : Real.log (2 + x) ≤ 4 * √x := by
    have h := Real.log_le_rpow_div (x := 2 + x) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) = 1 / (2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h
    have h2 : √(2 + x) ≤ 2 * √x := by
      calc √(2 + x) ≤ √((2 * √x) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * √x := Real.sqrt_sq (by positivity)
    have h3 : √(2 + x) / (1 / (2 : ℝ)) = 2 * √(2 + x) := by ring
    linarith
  have h32 : x ^ (-(3 / 2 : ℝ)) = (x * √x)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc 2 / (1 + (x - 1) ^ 2) * Real.log (2 + x) ≤ 2 / (1 + (x - 1) ^ 2) * (4 * √x) :=
        mul_le_mul_of_nonneg_left w463900 (by positivity)
    _ ≤ 40 / (x * √x) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have he : 2 * (4 * √x) * (x * √x) = 8 * x * (√x * √x) := by ring
        rw [he, hs]
        nlinarith [sq_nonneg (x - 5 / 4)]
    _ = 40 * x ^ (-(3 / 2 : ℝ)) := by rw [h32, div_eq_mul_inv]

theorem w868413 : Summable w889665 := by
  refine Summable.of_norm_bounded_eventually ((Real.summable_abs_int_rpow
    (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 40) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  rw [Real.norm_of_nonneg (w303200 n)]
  have hg : w938749 n = |(n : ℝ)| - 1 := max_eq_left (by linarith)
  simpa only [w889665, hg] using w293805 h1

theorem w958657 : Tendsto (fun ε : ℝ => ∑' n, term ε n) (𝓝 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0 : ℝ)) (f := term)
    (g := fun n => term 0 n) w868413 (fun n => ?_) ?_
  · simpa [term] using h
  · have hc : Continuous fun ε : ℝ => term ε n := by
      unfold term
      exact Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun ε => by positivity)
        continuous_const
    exact hc.tendsto 0
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with ε hε n
    rw [Real.norm_of_nonneg (v504607 ε n)]
    exact w955161 (by nlinarith [hε.1, hε.2]) n

theorem w916010 {a M ε t : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (h1 : a ≤ M * ε)
    (h2 : t ≠ 0 → a ≤ M / |t|) : a ^ 2 ≤ M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * t ^ 2)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_or_gt (ε * |t|) 1 with h | h
  · have hu : ε ^ 2 * t ^ 2 ≤ 1 := by
      have := pow_le_one₀ (n := 2) (mul_nonneg hε.le (abs_nonneg t)) h
      rwa [mul_pow, sq_abs] at this
    have w158765 : a ^ 2 ≤ (M * ε) ^ 2 := pow_le_pow_left₀ ha h1 2
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  · have ht : t ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    have htp : 0 < |t| := abs_pos.mpr ht
    have hat : a * |t| ≤ M := (le_div_iff₀ htp).mp (h2 ht)
    have w288555 : a ^ 2 * t ^ 2 ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg t)) hat 2
      rwa [mul_pow, sq_abs] at this
    have hu : 1 ≤ ε ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one h.le 2
      rwa [one_pow, mul_pow, sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a),
      mul_le_mul_of_nonneg_left w288555 (sq_nonneg ε)]

end w998976

open Complex MeasureTheory w998976

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem v478720.w912048 (D : v478720 sh) (k : D.idx) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun t : ℝ => D.v668546 k δ t := by
  have hf := D.w112260 k
  have hd : Continuous (deriv (D.fn k)) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  have hp : Continuous fun t : ℝ => (1 / 2 + δ + t * I : ℂ) := by fun_prop
  refine Complex.continuous_re.comp ?_
  simp only [logDeriv_apply]
  refine (hd.comp hp).div (hf.continuous.comp hp) fun t => D.w566979 k _ ?_
  simp
  linarith

theorem v478720.w395792 (D : v478720 sh) (η : ℝ) (hη : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧
    ∀ (ε M T δ : ℝ) (F : G → ℝ → ℝ), 0 < ε → ε ≤ ε0 → 0 ≤ M → 0 < δ → δ ≤ 1 →
      (∀ τ t, ‖w857576 T (F τ) t‖ ≤ M * ε ∧ (t ≠ 0 → ‖w857576 T (F τ) t‖ ≤ M / |t|)) →
      D.w172219 T δ F ≤ ENNReal.ofReal (η * M ^ 2) := by
  obtain ⟨C, hC, -⟩ := D.w157998
  have w821773 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hK : 0 ≤ (Fintype.card D.idx : ℝ) * (Fintype.card G : ℝ) * max C 1 := by positivity
  have hpos : 0 < η / ((Fintype.card D.idx : ℝ) * (Fintype.card G : ℝ) * max C 1 + 1) := by
    positivity
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (w958657 (Iio_mem_nhds hpos))
  refine ⟨min (r / 2) 1, by positivity, ?_⟩
  intro ε M T δ F hε hε0 hM hδ hδ1 hF
  have hA : ∑' n, term ε n <
      η / ((Fintype.card D.idx : ℝ) * (Fintype.card G : ℝ) * max C 1 + 1) := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    linarith [min_le_left (r / 2) 1]
  have w316566 : ε ^ 2 ≤ 1 := by nlinarith [min_le_right (r / 2) 1]
  have hsum : Summable fun n => term ε n :=
    Summable.of_nonneg_of_le (v504607 ε) (w955161 w316566) w868413
  have w671926 : 0 ≤ ∑' n, term ε n := tsum_nonneg (v504607 ε)
  have hS : ∀ n : ℤ, ∀ t ∈ Set.Ioc (n : ℝ) (n + 1), ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2))) := by
    intro n t ht
    have hb : ∀ τ : G, ‖w857576 T (F τ) t‖ ^ 2 ≤ M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)) := by
      intro τ
      refine (w916010 (norm_nonneg _) hε (hF τ t).1 (hF τ t).2).trans ?_
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        (sq_nonneg M)
      nlinarith [w068446 ht, sq_nonneg ε]
    calc ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2 ≤ ∑ w354584 : G, M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)) :=
          Finset.sum_le_sum fun τ _ => hb τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk : ∀ k : D.idx, ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| *
      ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2) ≤
      ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * ∑' n, term ε n) := by
    intro k
    have hwc := D.w912048 k hδ
    have hn : ∀ n : ℤ, ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), ENNReal.ofReal (|D.v668546 k δ t| *
        ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2) ≤
        ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * term ε n) := by
      intro n
      have hint : IntegrableOn (fun t => |D.v668546 k δ t|) (Set.Ioc (n : ℝ) (n + 1)) :=
        (hwc.abs.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hloc : ∫ t in Set.Ioc (n : ℝ) (n + 1), |D.v668546 k δ t| ≤
          max C 1 * Real.log (2 + |(n : ℝ)|) := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        exact (hC k δ n hδ hδ1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (w306605 n))
      have hc0 : 0 ≤ (Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2))) := by
        positivity
      calc ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), ENNReal.ofReal (|D.v668546 k δ t| *
            ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2)
          ≤ ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), ENNReal.ofReal |D.v668546 k δ t| *
            ENNReal.ofReal ((Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)))) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            rw [← ENNReal.ofReal_mul (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hS n t ht) (abs_nonneg _))
        _ = (∫⁻ t in Set.Ioc (n : ℝ) (n + 1), ENNReal.ofReal |D.v668546 k δ t|) *
            ENNReal.ofReal ((Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)))) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ t in Set.Ioc (n : ℝ) (n + 1), |D.v668546 k δ t|) *
            ENNReal.ofReal ((Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)))) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => abs_nonneg _)]
        _ ≤ ENNReal.ofReal (max C 1 * Real.log (2 + |(n : ℝ)|)) *
            ENNReal.ofReal ((Fintype.card G : ℝ) * (M ^ 2 * (2 * ε ^ 2 / (1 + ε ^ 2 * w938749 n ^ 2)))) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hloc) _
        _ = ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * term ε n) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg w821773.le (w306605 n))]
            congr 1
            simp only [term]
            ring
    calc ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| * ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2)
        = ∫⁻ t in ⋃ n : ℤ, Set.Ioc (n : ℝ) (n + 1),
            ENNReal.ofReal (|D.v668546 k δ t| * ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2) := by
          rw [iUnion_Ioc_intCast, Measure.restrict_univ]
      _ ≤ ∑' n : ℤ, ∫⁻ t in Set.Ioc (n : ℝ) (n + 1),
            ENNReal.ofReal (|D.v668546 k δ t| * ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℤ, ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * term ε n) :=
          ENNReal.tsum_le_tsum hn
      _ = ENNReal.ofReal (∑' n : ℤ, (Fintype.card G : ℝ) * M ^ 2 * max C 1 * term ε n) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (by positivity) (v504607 ε n)) (hsum.mul_left _)).symm
      _ = ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * ∑' n, term ε n) := by
          rw [tsum_mul_left]
  have hfin : (Fintype.card D.idx : ℝ) *
      ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * ∑' n, term ε n) ≤ η * M ^ 2 := by
    have h1 : (Fintype.card D.idx : ℝ) * (Fintype.card G : ℝ) * max C 1 * ∑' n, term ε n ≤ η := by
      have h2 := (lt_div_iff₀ (by linarith)).mp hA
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
    linarith
  calc D.w172219 T δ F
      ≤ ∑ _k : D.idx, ENNReal.ofReal ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * ∑' n, term ε n) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal ((Fintype.card D.idx : ℝ) *
          ((Fintype.card G : ℝ) * M ^ 2 * max C 1 * ∑' n, term ε n)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (η * M ^ 2) := ENNReal.ofReal_le_ofReal hfin

end w920300
