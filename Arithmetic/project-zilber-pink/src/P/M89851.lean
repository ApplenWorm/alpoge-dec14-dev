module

public import P.M13756

import P.M98009

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w052702 w485894 w702044 w070878 v954643 w964486)
export _root_.w357961.w080701 (w605177 w864151 e v812354 w990774 w099946)
export _root_.w357961.w080701 (v054334)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (B a w338977 m)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701.w485894
export _root_.w357961.w080701.w485894 (const v011996)
end w357961.w534253.w357961.w080701.w485894
namespace w357961.w534253.w357961.w080701.w714229
export _root_.w357961.w080701.w714229 (w477003 w077896 w492607 v929462 w296191 w344779)
export _root_.w357961.w080701.w714229 (w436866 w236361 w296501 v569417 w126647 w117456)
export _root_.w357961.w080701.w714229 (v428142 w938749 w509813 w876537 w704595 hom)
export _root_.w357961.w080701.w714229 (w985597 v957874 w225868 w247593 w053178 w374657)
export _root_.w357961.w080701.w714229 (w599225)
end w357961.w534253.w357961.w080701.w714229
namespace w357961.w534253.w357961.w080701.w714229.w077896
export _root_.w357961.w080701.w714229.w077896 (w609085 v624374 w087432 w425445)
end w357961.w534253.w357961.w080701.w714229.w077896
namespace w357961.w534253.w357961.w080701.w714229.w492607
export _root_.w357961.w080701.w714229.w492607 (w280450 v340681 w477045)
end w357961.w534253.w357961.w080701.w714229.w492607
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def v579514 (η l : ℝ) : ℝ := l * (1 + η / 2)

def v489123 (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def w247121 (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (v579514 η l)

def v384309 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def w452652 (η l : ℝ) : ℝ≥0 := (v579514 η l).toNNReal

def v034202 (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (v579514 η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def w609296 (η l : ℝ) : ℝ → ℝ≥0 := (w247121 η l).indicator 1

structure w478944 (p : ℕ) (η l : ℝ) : Prop where
  w868376 : 7 ≤ p
  w512593 : 0 < η
  w173977 : η < 1 / 4
  w129448 : 1 ≤ lo η l
  hip : v579514 η l ≤ p

theorem w478944.v596482 {p : ℕ} {η l : ℝ} (h : w478944 p η l) : 1 ≤ l := by
  have h1 := h.w129448
  have := h.w512593
  have := h.w173977
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem w478944.w594645 {p : ℕ} {η l : ℝ} (w868376 : 7 ≤ p) (w512593 : 0 < η) (w173977 : η < 1 / 4) (w079641 : 2 ≤ l)
    (lp : 2 * l ≤ p) : w478944 p η l where
  w868376 := w868376
  w512593 := w512593
  w173977 := w173977
  w129448 := by unfold lo; nlinarith
  hip := by unfold v579514; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem w478944.w008915 {η l : ℝ} (h : w478944 p η l) : w247121 η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.w129448.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem w478944.w970058 {η l : ℝ} (h : w478944 p η l) : 0 < lo η l ∧ lo η l ≤ v579514 η l := by
  have := h.w512593; have := h.w173977; have := h.v596482; simp only [lo, v579514]; constructor <;> nlinarith

theorem w856684 (η l : ℝ) : w485894 p (w609296 η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]

theorem w107884 (η l : ℝ) : w485894 p (v034202 η l) := by
  have hc : Continuous (v034202 η l) := by unfold v034202; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem w542430 {η l : ℝ} (μ : ℝ) :
    ((w609296 η l μ : NNReal) : ℝ) = (w247121 η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]

private theorem w752870 {η l : ℝ} (h : w478944 p η l) (f : ℝ → ℝ) :
    ∫ μ, (w247121 η l).indicator f μ ∂w099946 p = ∫ μ in lo η l..v579514 η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.w970058
  rw [w247121, integral_indicator measurableSet_Ioo, w099946,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (v579514 η l) ⊆ Set.Ico 1 (p : ℝ) from h.w008915),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem w478944.w172837 {η l : ℝ} (h : w478944 p η l) : ∫ μ, (w609296 η l μ : ℝ) ∂w099946 p = v489123 η ∧
    ∫ μ, μ * (w609296 η l μ : ℝ) ∂w099946 p = v579514 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (w609296 η l μ : ℝ) ∂w099946 p = (v579514 η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.w970058
  have w954715 : ∀ n : ℕ, (fun μ => μ ^ n * (w609296 η l μ : ℝ)) = (w247121 η l).indicator (· ^ n) := by
    intro n; funext μ; rw [w542430]; by_cases hμ : μ ∈ w247121 η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (v579514 η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := w954715 0; simp only [pow_zero, one_mul] at h0
    rw [h0, w752870 h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), v489123, lo, v579514,
      mul_div_mul_left _ _ (by linarith [h.v596482] : l ≠ 0)]
  · have h1 := w954715 1; simp only [pow_one] at h1
    rw [h1, w752870 h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [w954715 2, w752870 h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem w478944.v596775 {η l : ℝ} (h : w478944 p η l) (μ : ℝ) :
    (v034202 η l μ : ℝ) ≤ η * l / 2 ∧ (0 < v034202 η l μ ↔ μ ∈ w247121 η l) := by
  have := h.w512593; have := h.v596482
  refine ⟨?_, ?_⟩
  · rw [v034202, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (v579514 η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (v579514 η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, v579514] at h1 h2 ⊢
    linarith
  · simp only [v034202, Real.toNNReal_pos, lt_min_iff, w247121, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem w478944.w433810 {η l : ℝ} (h : w478944 p η l) : η / 2 ≤ v489123 η ∧ v489123 η ≤ η ∧ Real.exp
    (v489123 η) ≤ 1 + η := by
  have := h.w512593; have := h.w173977
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [v489123, Real.exp_log hx0]; linarith

private theorem w945652 {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem w478944.w482297 {η l : ℝ} (h : w478944 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in w247121 η l, (max (l - ρ * v034202 η l μ) 0) ^ 2 ∂w099946 p ≤ l ^ 2 / ρ := by
  have := h.w512593; have := h.w173977; have := h.v596482
  obtain ⟨hlo, hle⟩ := h.w970058
  have w401770 : 0 < ρ := by linarith
  have w308160 : 0 < l := by linarith
  have w354342 : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have w167635 : ∀ μ ∈ Set.Icc (lo η l) (v579514 η l), μ⁻¹ * (max (l - ρ * v034202 η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (v579514 η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (v034202 η l μ : ℝ) = min (v579514 η l - μ) (2 * μ - 2 * lo η l) := by
      rw [v034202, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * v034202 η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (v579514 η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (v579514 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (v579514 η l - μ)) 0)]
    have e1 := w354342 (2 * (μ - lo η l)) (by linarith)
    have e2 := w354342 (v579514 η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (v034202 η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (v034202 η l) := by unfold v034202; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (w247121 η l) from measurableSet_Ioo),
    w752870 h]
  calc ∫ μ in lo η l..v579514 η l, μ⁻¹ * (max (l - ρ * v034202 η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..v579514 η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (v579514 η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact w167635
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..v579514 η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..v579514 η l, Real.exp (-(c * (v579514 η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (w945652 (by positivity)).1
        · exact (w945652 hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open w714229

private theorem w419470 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (w938749 N s t ω) = g (w964486 N ω) := by
  obtain ⟨h1, h2⟩ := w714229.w509813 N s (v054334 N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (v054334 N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem w610766 (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    v569417 (hom (v929462 N) γ μ) (fun t => hom (w938749 N s t) γ μ) =
      v569417 (hom (v929462 N) γ μ) (fun t => hom (w938749 N s' t) γ μ) := by
  simp only [v569417]
  congr 1
  have key := fun s₀ => w419470 N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (v929462 N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem w478944.w691907 {η l : ℝ} (h : w478944 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (w247121 : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * w964486 (w070878 p) ω ≤ 4 * lo η l - 3 * l := by
  have w868376 := h.w868376
  have w512593 := h.w512593
  have w173977 := h.w173977
  have w129448 := h.w129448
  have hip := h.hip
  have w180533 : lo η l = l * (1 - η / 4) := rfl
  have w687288 : v579514 η l = l * (1 + η / 2) := rfl
  have w454112 : (7 : ℝ) ≤ p := by exact_mod_cast w868376
  have μ1 := hμ.1
  have w403921 := hμ.2
  have l1 : 1 ≤ l := by
    rw [w180533] at w129448
    by_contra c
    push_neg at c
    nlinarith
  have w322938 : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [w687288] at hip; nlinarith
  have d0 := (w964486 (w070878 p) ω).coe_nonneg
  have w124972 : 5 * (w964486 (w070878 p) ω : ℝ) ≤ 3 * ω → μ * w964486 (w070878 p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * w964486 (w070878 p) ω) ≤ 3 * l := by nlinarith
    rw [w180533]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (w964486 (w070878 p) ((p : ℝ≥0) * ν) : ℝ) = p * w964486 (w070878 p) ν := by
    intro ν
    have e : w964486 (w070878 p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * w964486 (w070878 p) ν := (w605177 (w070878 p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact w124972 (w714229.w053178 w868376 a.1 a.2 w247121)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases w513460 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (w714229.w599225 w868376 w513460.1 w513460.2 (6 : ZMod p)).1
      have w326070 : (p : ℝ) * w964486 (w070878 p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * w964486 (w070878 p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left w326070 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * w964486 (w070878 p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * w964486 (w070878 p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := w714229.w053178 w868376 (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) w513460
      rw [e, hν] at h5
      apply w124972
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with w132548
    have w095436 : (p : ℝ≥0) * ν = ω := by rw [w132548]; exact mul_div_cancel₀ ω hp0.ne'
    have w935400 : (p : ℝ) * ν = ω := by rw [← w095436, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [w095436] at e
    by_cases w513460 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (w714229.w599225 w868376 w513460.1 w513460.2 (6 : ZMod p)).1
      have w872992 : (w964486 (w070878 p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * w964486 (w070878 p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (w964486 (w070878 p) ν : ℝ)) = (μ * p) * w964486 (w070878 p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left w872992 (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [w935400, hω]
      rw [w180533]
      rw [w687288] at hip
      nlinarith
    · have h5 := w714229.w053178 w868376 (ω := ν) (by nlinarith) (by nlinarith) w513460
      apply w124972
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem v673867 {η l : ℝ} (hP : w478944 p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (v929462 (w070878 p)) (fun _ => l.toNNReal) μ +
        hom (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ v384309 η l ∧
      hom (v929462 (w070878 p)) (fun _ => l.toNNReal) μ +
          hom (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - v384309 η l =
        v034202 η l μ ∧
      ((hom (v929462 (w070878 p)) (fun _ => l.toNNReal) μ +
          hom (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (v929462 (w070878 p)) (fun _ => l.toNNReal) μ +
          hom (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have w122007 := hP.w868376
  have w458178 := hP.w512593
  have w932457 := hP.w173977
  have w239942 := hP.v596482
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with w151379
  have hw : μ * (ω : ℝ) = l := by
    rw [w151379, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (v929462 (w070878 p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - w964486 (w070878 p) ω) / 2) := by
    rw [w714229.w296501 hμ0.le, w714229.w236361, w714229.w296191 w122007]
    push_cast
    rfl
  have hg : ∀ u, (hom (w938749 (w070878 p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * w938749 (w070878 p) (OnePoint.some 6) u ω := fun _ => w714229.w296501 hμ0.le
  have hab : (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 2) ω = w964486 (w070878 p) ω := by
    exact_mod_cast (w714229.w876537 w122007 ω).1
  have hθ : ((v384309 η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have w790300 : l * η ≤ l / 4 := by nlinarith
  have hD0 := (w964486 (w070878 p) ω).2
  have ha0 := (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have w055743 := (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have w353612 : 0 ≤ μ * (w964486 (w070878 p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have w611074 : μ * (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * w964486 (w070878 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have w373281 : μ * (w938749 (w070878 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * w964486 (w070878 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, v034202, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, v579514, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases w054873 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, w402477⟩ := w714229.w599225 w122007 w054873.1 w054873.2 (OnePoint.some 6)
    obtain ⟨w223927, w619322⟩ := w714229.w509813 (w070878 p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => w402477
    have hE : μ * (w964486 (w070878 p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [w223927, w619322 _ (w714229.w374657 w122007).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (w964486 (w070878 p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using w478944.w691907 hP hμ hw w054873
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp w054873 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem w939682 {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (w740289 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (v929462 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (w938749 N s u) γ μ = 0) ∧
      hom (v929462 N) γ μ + hom (w938749 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := w714229.w492607.v340681 (w714229.w225868 N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      w714229.w492607.v340681 (w714229.w247593 N s u) h0, ?_⟩
    simp [hb, h0, w714229.w492607.v340681 (w714229.w247593 N s s) h0]
  obtain ⟨w800715, w539582⟩ := w740289.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact w800715
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact w539582) (by positivity)
  obtain ⟨hd, w402477⟩ := w864151 N _ h1 h2
  obtain ⟨hgs, hgu⟩ := w714229.w509813 N s s fun h => by rw [w402477 h]; rfl
  have hle : w964486 N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : v929462 N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [v929462, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have w882351 : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub w882351, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace w052702
open _root_.w357961.w080701.w052702

variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {d d' : v954643 p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)

include hd hγ

theorem w075728 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.w543273 (y v)) (s) :
    v812354 p N (fun v => B.F γ (w990774 p d d' v) ⊞₂ y v) s = v812354 p N (fun v => B.F γ (w990774 p d d' v)) s
        ⊞₂ v812354 p N y s ∧
    w530770 (v812354 p N (fun v => B.F γ (w990774 p d d' v)) s) (v812354 p N y s) = 0 := by
  obtain ⟨B', -, w847363, w745081⟩ := w714229.w126647 B hd
  have hy' : ∀ v ∈ N, B'.w543273 (y v) := fun v w573381 => w847363 _ (hy v w573381)
  simp only [w745081 γ hγ]
  refine ⟨w714229.v428142 B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [w714229.w704595 B' N s hγ]
  · rw [w714229.w704595 B' N s hγ, w903466.w044525]
    exact w714229.w077896.w087432 B' (w714229.w117456 N s hγ)
      ((w052702.w338977 B').fib N y s hy')

theorem w544407 {γ' : ℝ → ℝ≥0} (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    v812354 p N (fun v => B.F (γ + γ') (w990774 p d d' v)) s =
      v812354 p N (fun v => B.F γ (w990774 p d d' v)) s ⊞₂ v812354 p N
          (fun v => B.F γ' (w990774 p d d' v)) s := by
  obtain ⟨B', -, -, w745081⟩ := w714229.w126647 B hd
  simp only [w745081 _ hγ, w745081 _ hγ', w745081 _ (hγ.add hγ')]
  rw [w714229.w704595 B' N s hγ, w714229.w704595 B' N s hγ',
    w714229.w704595 B' N s (hγ.add hγ')]
  exact w714229.w436866 B' N s hγ hγ' h0

theorem w224904 (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    v812354 p N (fun v => B.F γ (w990774 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (w990774 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (w990774 p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := w714229.w126647 B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    w939682 N s hμ.1 (h μ hμ)
  have w619250 := w714229.w985597 (p := p) hst
  have hbase := w714229.w492607.w477045 (w714229.w225868 N) hγ
  have w328243 := fun u =>
    w714229.w492607.w477045 (w714229.w247593 N s u) hγ
  have hk : w485894 p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).v121055 measurable_real_toNNReal
  have hi1 : w485894 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    w485894.v011996.v371112 ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (w990774 p d d' v)) = w714229.v957874 B' γ from funext (hB' γ hγ),
    w714229.w704595 B' N s hγ, w714229.w344779,
    w714229.w077896.w609085 B' (w714229.w117456 N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine w714229.w477003 B' (hbase.add (w328243 s)) (hk)
      (w619250.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine w714229.w477003 B' (hbase.add (w328243 t)) (hi1)
      (w619250.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end w052702

theorem w047797 (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, w485894 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, w485894 p γ → ∀ s, w225675 (v812354 p N (fun v => B.F γ (w990774 p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => w714229.v569417 (w714229.hom (w714229.v929462 N) (fun _ => τ) μ)
    (fun t => w714229.hom (w714229.w938749 N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [v569417, (w225868 N).v340681 (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (w247593 N OnePoint.infty t).v340681 (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact w714229.w077896.v624374 (w714229.w117456 N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, w745081⟩ := w714229.w126647 B hd
    simp only [w745081 γ hγ]
    rw [w714229.w704595 B' N s hγ, w714229.w344779,
      w714229.w077896.w425445 B' (w714229.w117456 N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => w610766 N s OnePoint.infty γ μ)

theorem w055835 {η l : ℝ} (h : w478944 p η l) : ∃ w225239 w471001 : ℝ → ℝ≥0, w485894 p w225239
    ∧ w485894 p w471001 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, w471001 μ ≤ v384309 η l ∧ w225239 μ - v384309 η l = v034202 η l μ ∧
        (w225239 μ + w471001 μ : ℝ) = 3 * l) ∧
    ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        v812354 p (w070878 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (w990774 p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator w225239) (w990774 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator w471001)
              (w990774 p d d' (2 : ZMod p)) := by
  have w122007 := h.w868376
  have hb := w714229.w225868 (w070878 p)
  have hg := w714229.w247593 (w070878 p) (OnePoint.some 6)
  have hc := w485894.const (p := p) l.toNNReal
  have w270758 := (w714229.w492607.w477045 hb hc).add
    (w714229.w492607.w477045 (hg (OnePoint.some 6)) hc)
  have hp2 := (w714229.w492607.w477045 hb hc).add
    (w714229.w492607.w477045 (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, w270758, hp2, fun μ hμ => v673867 h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, w745081⟩ := w714229.w126647 B hd
  have w234599 := hc.v371112 hS
  simp only [w745081 _ w234599, w745081 _ (w270758.v371112 hS), w745081 _ (hp2.v371112 hS)]
  rw [w714229.w704595 B' _ _ w234599, w714229.w344779, w714229.w077896.w609085 B'
    (w714229.w117456 _ _ w234599) (w714229.w374657 w122007) fun u w911673 h2 μ _ => by
      simp only [w714229.hom, ((w714229.w876537 w122007 _).2 u w911673 h2), mul_zero]]
  simp only [w714229.w492607.w280450 hb, w714229.w492607.w280450 (hg _),
    Set.indicator_add']

end w357961.w534253.w357961.w080701
