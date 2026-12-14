module

public import P.M13756
import P.M98009

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w080701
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
  w079641 : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem w478944.w406919 {η l : ℝ} (h : w478944 p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.w173977, h.w079641]
private theorem w478944.w762590 {η l : ℝ} (h : w478944 p η l) : lo η l < v579514 η l := by
  rw [lo, v579514]; nlinarith [h.w512593, h.w079641]
private theorem w478944.w518708 {η l : ℝ} (h : w478944 p η l) : v579514 η l ≤ 9 / 8 * l := by
  rw [v579514]; nlinarith [h.w173977, h.w079641]
theorem w478944.w008915 {η l : ℝ} (h : w478944 p η l) : w247121 η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.w406919, h.w079641], by linarith [hμ.2, h.w518708, h.w079641, h.lp]⟩
theorem w856684 (η l : ℝ) : w485894 p (w609296 η l) := (w485894.const 1).v371112 measurableSet_Ioo
theorem w107884 (η l : ℝ) : w485894 p (v034202 η l) := by
  refine ⟨by unfold v034202; fun_prop, (v579514 η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem w478944.w688102 {η l : ℝ} (h : w478944 p η l) (f : ℝ → ℝ) :
    ∫ μ in w247121 η l, f μ ∂w099946 p = ∫ μ in lo η l..v579514 η l, μ⁻¹ * f μ := by
  have w766448 : MeasurableSet (w247121 η l) := measurableSet_Ioo
  rw [w099946, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ w766448,
    Measure.restrict_restrict w766448, Set.inter_eq_left.2 h.w008915, intervalIntegral.integral_of_le h.w762590.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun w766448 fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.w008915 hμ).1)), smul_eq_mul]
private theorem w478944.w347532 {η l : ℝ} (h : w478944 p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (w609296 η l μ : ℝ) ∂w099946 p = (v579514 η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (w609296 η l μ : ℝ)) = (w247121 η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  rw [ind, integral_indicator (s := w247121 η l) measurableSet_Ioo, h.w688102, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.w762590.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.w406919, h.w079641]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem w478944.w172837 {η l : ℝ} (h : w478944 p η l) : ∫ μ, (w609296 η l μ : ℝ) ∂w099946 p = v489123 η ∧
    ∫ μ, μ * (w609296 η l μ : ℝ) ∂w099946 p = v579514 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (w609296 η l μ : ℝ) ∂w099946 p = (v579514 η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.w347532 0, by simpa [one_add_one_eq_two] using h.w347532 1⟩
  have ind : (fun μ => (w609296 η l μ : ℝ)) = (w247121 η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  have pos : 0 < lo η l := by linarith [h.w406919, h.w079641]
  rw [ind, integral_indicator (s := w247121 η l) measurableSet_Ioo, h.w688102]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.w762590), v579514, lo, mul_div_mul_left _ _ (by linarith [h.w079641]), v489123]
theorem w478944.v596775 {η l : ℝ} (h : w478944 p η l) (μ : ℝ) :
    (v034202 η l μ : ℝ) ≤ η * l / 2 ∧ (0 < v034202 η l μ ↔ μ ∈ w247121 η l) := by
  constructor
  · have h₁ := min_le_left (v579514 η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (v579514 η l - μ) (2 * μ - 2 * lo η l)
    rw [v034202, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.w512593, h.w079641])
    simp only [v579514, lo] at h₁ h₂ ⊢
    linarith
  · rw [v034202, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem w478944.w433810 {η l : ℝ} (h : w478944 p η l) : η / 2 ≤ v489123 η ∧ v489123 η ≤ η ∧ Real.exp (v489123 η) ≤ 1 + η := by
  have h₀ := h.w512593
  have h₁ : 0 < 1 - η / 4 := by linarith [h.w173977]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.w173977]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [v489123, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.w173977]
private theorem w680737 {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem w478944.w482297 {η l : ℝ} (h : w478944 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in w247121 η l, (max (l - ρ * v034202 η l μ) 0) ^ 2 ∂w099946 p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.w079641]
  have hlo : 0 < lo η l := by linarith [h.w406919]
  have w694965 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (v579514 η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (v579514 η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (v579514 η l),
      μ⁻¹ * (max (l - ρ * v034202 η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((w680737 hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [v034202, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (v579514 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * v034202 η l μ) 0) ^ 2) volume (lo η l) (v579514 η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold v034202; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.w762590.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.w688102]
  refine (intervalIntegral.integral_mono_on h.w762590.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (v579514 η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (v579514 η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.w406919]))

namespace w052702
variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {d d' : v954643 p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
include hd hγ
theorem w075728 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.w543273 (y v)) (s) :
    v812354 p N (fun v => B.F γ (w990774 p d d' v) ⊞₂ y v) s = v812354 p N (fun v => B.F γ (w990774 p d d' v)) s ⊞₂ v812354 p N y s ∧
    w530770 (v812354 p N (fun v => B.F γ (w990774 p d d' v)) s) (v812354 p N y s) = 0 := by
  obtain ⟨B', -, w403448, e⟩ := w714229.w126647 B hd
  have hy' := fun v w573381 => w403448 _ (hy v w573381)
  simp only [e γ hγ]
  rw [w714229.w704595 B' N s hγ, w044525]
  exact ⟨w714229.v428142 B' N s hy' hγ, (w714229.w117456 N s hγ).w087432 B' (B'.w338977.fib N y s hy')⟩
theorem w544407 {γ' : ℝ → ℝ≥0} (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    v812354 p N (fun v => B.F (γ + γ') (w990774 p d d' v)) s =
      v812354 p N (fun v => B.F γ (w990774 p d d' v)) s ⊞₂ v812354 p N (fun v => B.F γ' (w990774 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := w714229.w126647 B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [w714229.w704595 B' N s hγ, w714229.w704595 B' N s hγ', w714229.w704595 B' N s (hγ.add hγ'), w714229.w436866 B' N s hγ hγ' h0]
theorem w224904 (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    v812354 p N (fun v => B.F γ (w990774 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (w990774 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (w990774 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := w714229.w126647 B hd
  have w117456 := w714229.w117456 N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => w714229.w939682 N s hμ.1 (h μ hμ)
  have h₁ : w485894 p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).v121055 measurable_real_toNNReal
  have h₂ : w485894 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    w485894.v011996.v371112 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, w714229.w704595 B' N s hγ, w714229.w344779, w117456.w609085 B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact w714229.w477003 B' (w117456.base.add (w117456.w938749 s)) h₁ (w888454 s) fun μ hμ => (r μ hμ).2.2
  · exact w714229.w477003 B' (w117456.base.add (w117456.w938749 t)) h₂ (w888454 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end w052702
theorem w047797 (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, w485894 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, w485894 p γ → ∀ s, w225675 (v812354 p N (fun v => B.F γ (w990774 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => w714229.v569417 (w714229.hom (w714229.v929462 N) (fun _ => τ) μ)
    fun t => w714229.hom (w714229.w938749 N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (w714229.w117456 N _ hγ).v624374 hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [w714229.v569417, (w714229.w225868 N).v340681, (w714229.w247593 N _ _).v340681]
  · obtain ⟨B', hm, -, e⟩ := w714229.w126647 B hd
    simp only [e γ hγ]
    rw [w714229.w697910 N s OnePoint.infty, w714229.w704595 B' N _ hγ, w714229.w344779, (w714229.w117456 N _ hγ).w425445, hm]
    rfl
private theorem w478944.v673867 {η l : ℝ} (h : w478944 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x w614427 g₂ : ℝ≥0}
    (hx : x = w714229.hom (w714229.v929462 (w070878 p)) (fun _ => l.toNNReal) μ)
    (h₆ : w614427 = w714229.hom (w714229.w938749 (w070878 p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = w714229.hom (w714229.w938749 (w070878 p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ v384309 η l ∧ x + w614427 - v384309 η l = v034202 η l μ ∧ (x + w614427 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.w079641]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [w714229.w190138 pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (v384309 η l : ℝ) = 3 * l - v579514 η l := by
    rw [v384309, Real.coe_toNNReal _ (by nlinarith [h.w173977]), v579514]; ring
  have w425588 : (v384309 η l : ℝ) = 2 * lo η l := by rw [hθ, v579514, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * w964486 (w070878 p) ω) / 2 := by
    rw [hx, w714229.w296501 pos.le, w714229.w236361, w714229.w296191 h.w868376]
    change μ * (((3 : ℕ) * ω - w964486 (w070878 p) ω) / 2) = _
    push_cast
    linarith
  have eg : (w614427 + g₂ : ℝ) = μ * w964486 (w070878 p) ω := by
    rw [h₆, h₂, w714229.w296501 pos.le, w714229.w296501 pos.le, ← mul_add, ← NNReal.coe_add, (w714229.w876537 h.w868376 ω).1]
  have hlo := h.w406919
  have hhi := h.w518708
  have nn : 0 ≤ μ * w964486 (w070878 p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, v034202, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases w247121 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := w714229.w599225 h.w868376 w247121.1 w247121.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, w714229.hom, ω, (w714229.w509813 _ _ _ fun _ => w.2).2 _ (w714229.w374657 h.w868376).symm]
    have gp : μ * w964486 (w070878 p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := w714229.w053178 h.w868376 (ω := ω) (by nlinarith [hμ.2, h.w079641, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) w247121
    have gp : 5 * (μ * w964486 (w070878 p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [w614427.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 w247121 with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem w055835 {η l : ℝ} (h : w478944 p η l) : ∃ w225239 w471001 : ℝ → ℝ≥0, w485894 p w225239 ∧ w485894 p w471001 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, w471001 μ ≤ v384309 η l ∧ w225239 μ - v384309 η l = v034202 η l μ ∧ (w225239 μ + w471001 μ : ℝ) = 3 * l) ∧
    ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        v812354 p (w070878 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (w990774 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator w225239) (w990774 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator w471001) (w990774 p d d' (2 : ZMod p)) := by
  have hc : w485894 p fun _ => l.toNNReal := .const _
  have w117456 := w714229.w117456 (w070878 p) (6 : ZMod p) hc
  have hp := w117456.base.add (w117456.w938749 (6 : ZMod p))
  have hm := w117456.base.add (w117456.w938749 (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.v673867 hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := w714229.w126647 B hd
  simp only [e _ (hc.v371112 hS)]
  rw [e _ (hp.v371112 hS), e _ (hm.v371112 hS), w714229.w704595 B' _ _ (hc.v371112 hS), w714229.w344779,
    (w714229.w117456 _ _ (hc.v371112 hS)).w609085 B' (w714229.w374657 h.w868376)
      fun u h₆ h₂ μ _ => by simp [w714229.hom, (w714229.w876537 h.w868376 _).2 u h₆ h₂]]
  simp only [(w714229.w225868 _).w280450, (w714229.w247593 _ _ _).w280450, ← Set.indicator_add']

end w357961.w080701
