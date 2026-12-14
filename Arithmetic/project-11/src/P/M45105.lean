module

public import P.M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem w275647 {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem w053885 {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have w766448 : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (w275647 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne w766448.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

theorem w581256 {deg : L → ℝ} {x : w560912 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    w615686 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, w615686]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem v804745.w234376 {x : w560912 L} {R : ℝ} (hR : v804745 x R) (w816320 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (w517048 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem w356731 {ι : Type*} {l : Filter ι} {x : w560912 L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.w234376 R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section w554195
variable {L' : Type*} [w694147 L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (w573381 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem w754229 (S : L) {y : w560912 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => w530770 (v777704 (f i S)) (v470658 (f i) (w573381 i) (ht i) y) - w530770 (v777704 S) y) l (𝓝 0) := by
  refine (w356731 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [w309117 (f i) (w573381 i), w694147.val_bot]
  · simp [ht, w573381]
  · rw [w881173, w881173, ← integral_sub (w164374 _ _)
      (w164374 _ _)]
    simp only [w040377, w573381, sub_sub_sub_cancel_right]

private theorem w812482 {x y : w560912 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => w530770 (v470658 (f i) (w573381 i) (ht i) x) (v470658 (f i) (w573381 i) (ht i) y) - w530770 x y) l (𝓝 0) := by
  refine (w356731 hx (fun i S => w530770 (v777704 (f i S)) (v470658 (f i) (w573381 i) (ht i) y) - w530770 (v777704 S) y)
    (fun i => ?_) (fun i => ?_) fun S => w754229 f w573381 ht lim S hy).congr fun i => ?_
  · simp [w309117 (f i) (w573381 i), w390320]
  · simp [ht, w259590, w274516]
  · rw [w447700, w447700, ← integral_sub (w527455 _ _) (w527455 _ _)]
    simp only [w040377, w274516, sub_sub_sub_cancel_right]

theorem w265126 (x y : w560912 L) :
    Tendsto (fun i => w530770 (v470658 (f i) (w573381 i) (ht i) x) (v470658 (f i) (w573381 i) (ht i) y)) l (𝓝 (w530770 x y)) := by
  have w362796 : ∀ i z, w225675 (v470658 (f i) (w573381 i) (ht i) z) = w225675 z := fun i z => (w023146 _ _ _ z z).2
  have short : ∀ i z z', dist (v470658 (f i) (w573381 i) (ht i) z) (v470658 (f i) (w573381 i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (w670827 (f i) (w573381 i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, w287158⟩ := w020530 x (ε := ε / 5 / (w225675 y + 1)) (by have := w603083 y; positivity)
  obtain ⟨y', -, hy', -, w738747⟩ := w020530 y (ε := ε / 5 / (w225675 x' + 1)) (by have := w603083 x'; positivity)
  rw [lt_div_iff₀ (by have := w603083 y; positivity)] at w287158
  rw [lt_div_iff₀ (by have := w603083 x'; positivity)] at w738747
  filter_upwards [Metric.tendsto_nhds.1 (w812482 f w573381 ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := w366186 y x x'
  have h₂ := w366186 x' y y'
  have h₃ := (w366186 (v470658 (f i) (w573381 i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (w603083 _))
  have h₄ := (w366186 (v470658 (f i) (w573381 i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (w603083 _))
  rw [w362796] at h₃ h₄
  rw [w044525 y, w044525 y] at h₁
  rw [w044525 (v470658 (f i) (w573381 i) (ht i) y), w044525 (v470658 (f i) (w573381 i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end w554195

end w560912
end w357961
