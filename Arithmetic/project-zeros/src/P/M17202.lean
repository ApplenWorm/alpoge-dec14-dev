module

public import P.M82095
public import P.M47649
public import P.M30363
public import P.M42665
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace w920300.w450216

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def w720025 (D : v478720 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * w519685 ξ h s +
    dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem w475691 (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem w777686 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖w519685 ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have w613789 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have w980778 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := w212926 hξ hh (s := s) (by linarith)
  have w646646 : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have w728137 : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn w980778 (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact w728137
  have w567160 : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖w519685 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) w567160 hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem w122336 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have w922698 : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (w519685 ξ h) z := w192789 hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => w519685 ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact w922698)
  exact (h1.sub h2).differentiableWithinAt

theorem w042254 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ w227138 : ℝ, 0 ≤ w227138 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        w227138 / (1 + |s.im|) ^ 2 := by
  have hd := w122336 hξ hh
  have w986391 : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨w229605, w406952⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono w986391)
  obtain ⟨w613442, w216465⟩ : ∃ w613442 : ℝ, w613442 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have w943979 : 0 ≤ w613442 := by
    rw [w216465]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, w038255⟩ : ∃ t1 : ℝ, t1 = ‖w519685 ξ h 1‖ := ⟨_, rfl⟩
  have w122504 : 0 ≤ t1 := by rw [w038255]; exact norm_nonneg _
  have w066802 := abs_nonneg w229605
  refine ⟨9 * |w229605| + 3 / 2 * (w613442 + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := w406952 s hmem
    have w746734 : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have w004267 : |w229605| ≤ 9 * |w229605| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left w746734 w066802]
    calc _ ≤ |w229605| := hb.trans (le_abs_self _)
      _ ≤ 9 * |w229605| / (1 + |s.im|) ^ 2 := w004267
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : w519685 ξ h 1 - w519685 ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have w980778 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) w980778
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖w519685 ξ h s‖ ≤ w613442 / (1 + |s.im|) := by
      refine (w777686 hξ hh h0 h1).trans ?_
      rw [← w216465]
      exact div_le_div_of_nonneg_left w943979 hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖w519685 ξ h s - w519685 ξ h 1 * (2 / (s + 1))‖ ≤ (w613442 + 4 * t1) / (1 + |s.im|) := by
      calc ‖w519685 ξ h s - w519685 ξ h 1 * (2 / (s + 1))‖
          ≤ ‖w519685 ξ h s‖ + ‖w519685 ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ w613442 / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← w038255]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 w122504)
        _ = (w613442 + 4 * t1) / (1 + |s.im|) := by ring
    have w387345 : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have w190203 : 0 ≤ (w613442 + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖w519685 ξ h s - w519685 ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((w613442 + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left w190203 (by positivity) w387345)
      _ = 3 / 2 * (w613442 + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem w337535 (D : v478720 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (w720025 D σ ξ h) z := by
  have w333658 : 0 < z.re := by linarith
  have w760782 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have w713276 : D.fn k z ≠ 0 := D.w566979 k z hz
    exact (((D.w112260 k).analyticAt z).deriv.differentiableAt).div ((D.w112260 k) z) w713276
  have w285409 : DifferentiableAt ℂ (w519685 ξ h) z := w192789 hξ hh w333658
  have w441784 := (w122336 hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from w333658))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * w519685 ξ h s +
    dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem w774601 (D : v478720 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖w720025 D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨w473844, -, w686387⟩ := D.w157998
  obtain ⟨w227138, w010415, w243701⟩ := w042254 hξ hh
  obtain ⟨w613442, w216465⟩ : ∃ w613442 : ℝ, w613442 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨w189078, w190810⟩ : ∃ w189078 : ℝ, w189078 = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have w800889 : 0 ≤ w189078 := by rw [w190810]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨w189078 * 40 * |w473844| * w613442 + w227138, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have w823810 : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have w463900 := w475691 s.im
  have w760782 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |w473844| * √(1 + |s.im|) := by
    intro k
    have hk := w686387 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : w473844 * Real.log (2 + |s.im|) / (1 / 10) = 10 * (w473844 * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self w473844)) w823810,
      mul_nonneg (abs_nonneg w473844) (sub_nonneg.2 w463900)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ w189078 * (40 * |w473844| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [w190810, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (w760782 k) (norm_nonneg _)
  have htm : ‖w519685 ξ h s‖ ≤ w613442 / (1 + |s.im|) ^ 2 := by
    rw [w216465]
    exact w777686 hξ hh h0 h1
  have w488771 : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * w519685 ξ h s‖ ≤
      w189078 * 40 * |w473844| * w613442 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ w189078 * (40 * |w473844| * √(1 + |s.im|)) * (w613442 / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg w800889 (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have w896916 : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have w776338 : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have w920032 : w227138 / (1 + |s.im|) ^ 2 ≤ w227138 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right w010415 w896916) (by positivity)
  calc ‖w720025 D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * w519685 ξ h s‖ +
          ‖dslope (fun z => w519685 ξ h z - w519685 ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ w189078 * 40 * |w473844| * w613442 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + w227138 / (1 + |s.im|) ^ 2 :=
        add_le_add w488771 (hcard.trans (w243701 s h0 h1))
    _ ≤ (w189078 * 40 * |w473844| * w613442 + w227138) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (w189078 * 40 * |w473844| * w613442 + w227138) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [w776338]

theorem w709230 (D : v478720 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => w720025 D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => w720025 D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, w720025 D σ ξ h (2 + t * I) = ∫ t : ℝ, w720025 D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := w774601 D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (w720025 D σ ξ h) z :=
    fun z h0 _ => w337535 D σ hξ hh (by linarith)
  have w712295 : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖w720025 D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have w795422 : ((x : ℂ) + y * I).re = x := by simp
    have w588651 : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [w795422]; exact hx0) (by rw [w795422]; exact hx1)
    rwa [w588651] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => w720025 D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have w795422 : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [w795422]; exact hx0) (by rw [w795422]; exact hx1)
    exact ContinuousAt.comp (g := w720025 D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => w720025 D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact w712295 x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := w637037.w604855 (f := w720025 D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => w712295 x y h0 h1)
  have w399631 := hint 2 (by norm_num) le_rfl
  have w324392 := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key w399631 w324392
  exact ⟨w399631, w324392, key.symm⟩

end w920300.w450216
