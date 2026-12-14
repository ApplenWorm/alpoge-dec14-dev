module
public import P.M19696
public import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime]

theorem w445751 (hW : w356041) : IsOpen (v383305 p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem w359971 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ v383305 p ∧ (w099946 p).real (V \ U) < ρ := by
  haveI := w357961.w560388.w478601.w059650 (p := p)
  obtain ⟨V₀, w625415, w846249, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := w099946 p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ v383305 p, w846249.inter (w445751 hW), fun x hx => ⟨w625415 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : w099946 p ((V₀ ∩ v383305 p) \ U) ≤ w099946 p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem w413342 (hW : w356041) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (w922893 : V ⊆ v383305 p) :
    w629832 p (w868153 V) (w868153 U) ≤ (p : ℝ) ^ 2 * (w099946 p).real (V \ U) ∧
      w629832 p (w868153 U) (w868153 V) ≤ (p : ℝ) ^ 2 * (w099946 p).real (V \ U) := by
  haveI := w357961.w560388.w478601.w059650 (p := p)
  have w167635 : ∀ μ, ((w868153 V μ : ℝ) - w868153 U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have w853659 := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold w868153
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem w853659]
      simp
    · by_cases w853659 : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨w853659, hμU⟩)]
        unfold w868153
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem w853659]
        have h1 := w150995 hW (w922893 w853659)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => w853659 h.1]
        unfold w868153
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem w853659]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (w099946 p) :=
    (integrable_const _).indicator (hV.diff hU)
  have w107972 : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂w099946 p = (p : ℝ) ^ 2 * (w099946 p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold w629832
    rw [← w107972]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall w167635)
  · unfold w629832
    rw [← w107972]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((w868153 U μ : ℝ) - w868153 V μ) ^ 2 ≤ _
    rw [show ((w868153 U μ : ℝ) - w868153 V μ) ^ 2 = ((w868153 V μ : ℝ) - w868153 U μ) ^ 2 by ring]
    exact w167635 μ

theorem w951815 {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have w809222 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) w809222
  push_cast
  linarith

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem w221471 (hW : w356041) {V : Set ℝ} (hV : IsOpen V) (w922893 : V ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    v812354 p N (w118096 S n m (w868153 V) E₁ E₂) s = (N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 V) E₁ E₂ s := by
  have hε := w951815 hk
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine w265864.w636099 ?_ (w674874 S hW hV w922893 hm hk hE s)
  have w974735 := w161665 S hW hV.measurableSet w922893 hm hk hE s
  rw [← w054696 S V w316566 s, w278054 S hW hV.measurableSet w922893 hm hε hE (N.card : ℝ≥0) s]
  refine w974735.trans (le_of_eq ?_)
  have w532320 : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub w316566]
  push_cast
  field_simp
  ring

theorem w402096 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 ((N.card : ℝ≥0) • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      w530770 (v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := w951815 hk
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have w532320 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have w395157 := w894523 hW hU hUI
  have key : v812354 p N (w118096 S n m (w868153 U) E₁ E₂) s =
      (N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with w782590
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, w922893, w108657⟩ := w359971 hW hU hUI (div_pos hρ hp0)
    obtain ⟨w124424, w352147⟩ := w413342 hW hU hVo.measurableSet hUV w922893
    have w740289 : (p : ℝ) ^ 2 * (w099946 p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at w108657
      linarith
    have w769639 := w894523 hW hVo.measurableSet w922893
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have w833284 : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [w782590]
      field_simp
    have w833458 : ∀ v, dist (w118096 S n m (w868153 U) E₁ E₂ v) (w118096 S n m (w868153 V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [w440556 S w395157 w769639 hm hE v, ← w833284]
      have h0 : 0 ≤ w629832 p (w868153 U) (w868153 V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [w352147, w740289]
    have w007697 : dist (w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 V) E₁ E₂ s)
        (w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [w802601 S w769639 w395157 hm w316566 hE s, ← w833284]
      have h0 : 0 ≤ w629832 p (w868153 V) (w868153 U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w316566
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [w124424, w740289]
    calc dist (v812354 p N (w118096 S n m (w868153 U) E₁ E₂) s)
          ((N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s)
        ≤ dist (v812354 p N (w118096 S n m (w868153 U) E₁ E₂) s) (v812354 p N (w118096 S n m (w868153 V) E₁ E₂) s) +
            dist (v812354 p N (w118096 S n m (w868153 V) E₁ E₂) s)
              ((N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((w714229.w928192 N s).trans (Finset.sum_le_sum fun v _ => w833458 v)) ?_
          rw [w221471 S hW hVo w922893 hm hk hE s, w903466.v039638]
          exact mul_le_mul_of_nonneg_left w007697 (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← w054696 S U w316566 s] at key
  have w415429 : v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [w415429, w206583]

end w883580.Cone
