module
public import P.M80103
public import P.M14967
import P.M70446

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (v455516)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w478601
open _root_.w357961
open _root_.w357961.w534253.w357961.w080701 hiding v455516
open _root_.w357961.w080701 hiding v455516
open w075803.w700974

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance w059650 : IsFiniteMeasure (w099946 p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem w388431 : w099946 p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem v839673 {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂w099946 p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem w762590 (hη : 0 < η) (hl : 0 < l) : lo η l < v579514 η l := by
  unfold lo v579514; nlinarith

theorem w184597 (hη : 0 < η) (hl : 0 < l) (h : w247121 η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ v579514 η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (w762590 hη hl)).1 h

theorem w811133 (hp : 7 ≤ p) (hη : 0 < η) (w018422 : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ v579514 η l ≤ p) : w478944 p η l where
  w868376 := hp
  w512593 := hη
  w173977 := w018422
  w129448 := h.1
  hip := h.2

theorem w585685 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ w247121 η l) : (∑ l ∈ Λ, c l • w609296 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [w609296, hμ]
  intro l' hl' ne
  have out : μ ∉ w247121 η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [w609296, out]

theorem w119406 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ w247121 η l) :
    (∑ l ∈ Λ, c l • w609296 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [w609296, hμ l hl]

def v952775 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (v455516 η - 1)⌉₊
open Classical in
def v205952 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (v952775 p η)).image (v903378 1 η 1)).filter fun l => w247121 η l ⊆ U
def v791119 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ v205952 p U η, g (lo η l) • w609296 η l

open Classical in
theorem w933788 (hl : l ∈ v205952 p U η) : w247121 η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem w898610 (hl : l ∈ v205952 p U η) : ∃ k, v903378 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem w807314 (hμ : μ ∉ U) : v791119 p U η g μ = 0 :=
  w119406 (fun l => g (lo η l)) fun _ hl h => hμ (w933788 hl h)

section w510657
variable (hη : 0 < η) (w018422 : η < 1 / 4)
include hη w018422

theorem w639054 (hl : l ∈ v205952 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := w898610 hl
  have := pow_pos (zero_lt_one.trans (w411127 hη w018422).1) k
  exact div_pos (by linarith) (by linarith)

theorem w600902 : ∀ l ∈ v205952 p U η, ∀ l' ∈ v205952 p U η, l < l' → v579514 η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := w898610 hl
  obtain ⟨k', rfl⟩ := w898610 hl'
  rw [w939766, w827387 w018422]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (w411127 hη w018422).1.le ?_) (by norm_num)
  exact (w894727 (θ := 1) (by norm_num) hη w018422 one_pos).lt_iff_lt.1 lt

theorem w968372 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    w695525.w733118 p η (v205952 p U η) :=
  ⟨fun _ hl => w811133 hp hη w018422 (w639054 hη w018422 hl)
    (w184597 hη (w639054 hη w018422 hl) ((w933788 hl).trans hU)), w600902 hη w018422⟩

theorem w149143 : (p : ℝ) ≤ v455516 η ^ v952775 p η := by
  have r := (w411127 hη w018422).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (v455516 η - 1)))
  have hb := one_add_mul_le_pow (a := v455516 η - 1) (by linarith) (v952775 p η)
  rw [add_sub_cancel] at hb
  unfold v952775 at hb ⊢
  linarith

theorem w802374 (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ v455516 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ v791119 p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := w411127 hη w018422
  obtain ⟨k, w578897, w053627⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : v455516 η ^ k < μ := lt_of_le_of_ne w578897 (off k).symm
  have len : 1 * 1 * v455516 η ^ (k + 1) - 1 * 1 * v455516 η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ w247121 η (v903378 1 η 1 k) := by
    rw [w247121, w827387 w018422, w939766]; exact ⟨by linarith, by linarith⟩
  have sub : w247121 η (v903378 1 η 1 k) ⊆ U := fun x hx => by
    rw [w247121, w827387 w018422, w939766] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have w292208 : k < v952775 p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), w149143 hη w018422 (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (v903378 1 η 1 k), ?_,
    w585685 (w600902 hη w018422) (fun l => g (lo η l)) ?_ mem⟩
  · rw [w827387 w018422, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 w292208, rfl⟩, sub⟩

theorem w405602 (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : v791119 p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ v205952 p U η, μ ∈ w247121 η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := w184597 hη (w639054 hη w018422 hl) ((w933788 hl).trans hU)
    have w168457 := w762590 hη (w639054 hη w018422 hl)
    exact (show v791119 p U η g μ = g (lo η l) from
      w585685 (w600902 hη w018422) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show v791119 p U η g μ = 0 from w119406 _ h).trans_le zero_le

end w510657

def w484530 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem w611256 (n : ℕ) : 0 < w484530 n := by unfold w484530; positivity

theorem w385519 (n : ℕ) : w484530 n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold w484530; linarith

theorem w533506 : Tendsto w484530 atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem w339146 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ v455516 (w484530 n) ^ k) :
    Tendsto (fun n => v791119 p U (w484530 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, w807314 hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, w578125⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => w484530 n * μ) atTop (𝓝 0) := by
    simpa using w533506.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := w802374 (g := g) (w611256 n) (w385519 n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact w578125 x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem w870971 : w485894 p (v791119 p U η g) :=
  Finset.sum_induction _ (w485894 p) (fun _ _ h h' => h.add h') (w485894.const 0)
    fun l _ => (w856684 η l).smul _

theorem w356731 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : w485894 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - v791119 p U (w484530 n) g μ : ℝ) ^ 2 ∂w099946 p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂w099946 p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (w870971 (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (w405602 (w611256 n) (w385519 n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (v791119 p U (w484530 n) g μ)])
  · filter_upwards [v839673 (p := p)
      (Set.countable_range fun q : ℕ × ℕ => v455516 (w484530 q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (w339146 hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem w957648 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : w485894 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ w695525.w733118 p η Λ ∧ (∀ l ∈ Λ, w247121 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • w609296 η l) μ : ℝ) ^ 2 ∂w099946 p < ε := by
  obtain ⟨n, h1, h2⟩ := ((w533506.eventually (gt_mem_nhds hε)).and
    ((w356731 hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨w484530 n, _, h1, w968372 (w611256 n) (w385519 n) hp hU', fun _ => w933788, h2⟩

end w357961.w534253.w357961.w560388.w478601
