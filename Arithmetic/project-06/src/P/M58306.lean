module
public import P.M68587
public import P.M83340
import P.M70446

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w478601
open w080701 hiding v455516
open w075803.w700974

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance w059650 : IsFiniteMeasure (w099946 p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem w388431 : w099946 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := w910652.w388431
theorem v839673 {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂w099946 p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem w762590 (hη : 0 < η) (hl : 0 < l) : lo η l < v579514 η l := by
  rw [lo, v579514]
  nlinarith
theorem w184597 (hη : 0 < η) (hl : 0 < l) (h : w247121 η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ v579514 η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (w762590 hη hl)).1 h
theorem w811133 (hp : 7 ≤ p) (hη : 0 < η) (w018422 : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ v579514 η l ≤ p / 2) :
    w478944 p η l := by
  rw [lo, v579514] at h
  exact ⟨hp, hη, w018422, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem w585685 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ w247121 η l) : (∑ l ∈ Λ, c l • w609296 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [w609296, Set.indicator_of_notMem fun hμ' => e (w695525.w258770 hd hl' hl hμ' hμ)]]
  simp [w609296, hμ]
theorem w119406 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ w247121 η l) :
    (∑ l ∈ Λ, c l • w609296 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [w609296, hμ l hl]

def v952775 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (v455516 η - 1)⌉₊
open Classical in
def v205952 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (v952775 p η)).image (v903378 1 η 2)).filter fun l => w247121 η l ⊆ U
def v791119 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ v205952 p U η, g (lo η l) • w609296 η l

theorem w933788 (hl : l ∈ v205952 p U η) : w247121 η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem w898610 (hl : l ∈ v205952 p U η) : ∃ k, v903378 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem w807314 (hμ : μ ∉ U) : v791119 p U η g μ = 0 :=
  w119406 _ fun _ hl h => hμ (w933788 hl h)

section w510657
variable (hη : 0 < η) (w018422 : η < 1 / 4)
include hη w018422

theorem w639054 (hl : l ∈ v205952 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := w898610 hl
  have := one_pos.trans (w411127 hη w018422).1
  exact div_pos (by positivity) (by linarith)
theorem w600902 : ∀ l ∈ v205952 p U η, ∀ l' ∈ v205952 p U η, l < l' → v579514 η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := w898610 hl
  obtain ⟨k', rfl⟩ := w898610 hl'
  rw [w939766, w827387 w018422]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (w411127 hη w018422).1.le
    ((w894727 (by norm_num) hη w018422 two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem w968372 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : w695525.w733118 p η (v205952 p U η) :=
  ⟨fun _ hl => w811133 hp hη w018422 (w639054 hη w018422 hl)
    (w184597 hη (w639054 hη w018422 hl) ((w933788 hl).trans hU)), w600902 hη w018422⟩

theorem w149143 : (p : ℝ) ≤ v455516 η ^ v952775 p η := by
  have r := (w411127 hη w018422).1
  have many : p / (v455516 η - 1) ≤ v952775 p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := v455516 η) (by linarith) (v952775 p η)]

theorem w802374 (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * v455516 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ v791119 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := w411127 hη w018422
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < v455516 η ^ k := by positivity
  have w669983 : lo η (v903378 1 η 2 k) = 2 * v455516 η ^ k := by rw [w827387 w018422, one_mul]
  have w535563 : v579514 η (v903378 1 η 2 k) = 2 * v455516 η ^ (k + 1) := by rw [w939766, one_mul]
  have mem : μ ∈ w247121 η (v903378 1 η 2 k) := by
    rw [w247121, w669983, w535563]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * v455516 η ^ (k + 1) - 2 * v455516 η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < v952775 p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (w149143 hη w018422))
    linarith [hμ.1, hμ.2]
  have sub : w247121 η (v903378 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [w247121, w669983, w535563] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, w585685 (w600902 hη w018422) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [w669983, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem w405602 (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    v791119 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ v205952 p U η, μ ∈ w247121 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := w184597 hη (w639054 hη w018422 hl) ((w933788 hl).trans hU)
    refine (w585685 (w600902 hη w018422) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (w119406 _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end w510657

def w484530 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem w611256 (n : ℕ) : 0 < w484530 n := by unfold w484530; positivity
theorem w385519 (n : ℕ) : w484530 n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [w484530]
  linarith
theorem w533506 : Tendsto w484530 atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem w339146 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * v455516 (w484530 n) ^ k) :
    Tendsto (fun n => v791119 p U (w484530 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => w484530 n * μ) atTop (𝓝 0) := by simpa using w533506.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := w802374 (g := g) (w611256 n) (w385519 n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [w807314 hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem w870971 : w485894 p (v791119 p U η g) := w695525.w093637 fun l _ => (w856684 η l).smul _

theorem w356731 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : w485894 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - v791119 p U (w484530 n) g μ : ℝ) ^ 2 ∂w099946 p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := w099946 p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - v791119 p U (w484530 n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      w870971.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (w388431 (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (v791119 p U (w484530 n) g μ : ℝ) ≤ C := w405602 (w611256 n) (w385519 n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (v791119 p U (w484530 n) g μ).coe_nonneg]
  · filter_upwards [v839673 (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * v455516 (w484530 q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (w339146 hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem w957648 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : w485894 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ w695525.w733118 p η Λ ∧ (∀ l ∈ Λ, w247121 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • w609296 η l) μ : ℝ) ^ 2 ∂w099946 p < ε := by
  obtain ⟨n, w253013, close⟩ := ((w533506.eventually_lt_const hε).and
    ((w356731 hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨w484530 n, v205952 p U (w484530 n), w253013, w968372 (w611256 n) (w385519 n) hp hU',
    fun _ => w933788, close⟩

end w357961.w560388.w478601
