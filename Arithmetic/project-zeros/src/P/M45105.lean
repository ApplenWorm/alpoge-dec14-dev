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

theorem w275647 {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := by
  intro t _
  have e : (fun a => χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} := by ext a; simp
  rw [e]
  exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ =>
    (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ)
      (s := {OrderDual.toDual v})).measurableSet

theorem w053885 {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v => ‖χ v‖).bddAbove
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    ((w275647 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun a => (norm_sub_le _ _).trans
      (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha => ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

theorem w581256 {deg : L → ℝ} {x : w560912 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    w615686 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [w615686, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha => by grind

theorem v804745.w234376 {x : w560912 L} {R : ℝ} (hR : v804745 x R) (w816320 : 0 ≤ R)
    (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have hb a : χ (x.step a) ≤ (Ioc (-R) R).indicator (fun _ => c) a := by
    have := hR.low a
    have := hR.high a
    grind [indicator_apply]
  refine (integral_mono (w517048 hx χ h₀ h₁)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
    hb).trans_eq ?_
  simp [integral_indicator_const _ measurableSet_Ioc, w816320, two_mul, add_mul]

private theorem w634156 {ι : Type*} {l : Filter ι} {x : w560912 L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  refine squeeze_zero_norm
    (a := fun i => volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i => (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a => ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ => (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

theorem w356731 {ι : Type*} {l : Filter ι} {x : w560912 L} (hx : (range x.step).Finite)
    (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  simpa [h₁] using w634156 hx χ h₀ lim

private theorem w557500 {L' : Type*} [w694147 L'] {ι : Type*} {l : Filter ι}
    {F : ι → w560912 L → w560912 L'} (hF : ∀ i z w, dist (F i z) (F i w) ≤ dist z w)
    (fin : ∀ z w : w560912 L, (range z.step).Finite → (range w.step).Finite →
      Tendsto (fun i => dist (F i z) (F i w)) l (𝓝 (dist z w))) (x y : w560912 L) :
    Tendsto (fun i => dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', -, hx', -, hxx⟩ := w020530 x e
  obtain ⟨y', -, hy', -, w315725⟩ := w020530 y e
  filter_upwards [Metric.tendsto_nhds.1 (fin x' y' hx' hy') _ e] with i hi
  linarith [(dist_dist_dist_le (F i x) (F i y) (F i x') (F i y')).trans
    (add_le_add (hF i x x') (hF i y y')), dist_dist_dist_le x y x' y',
    dist_comm (dist x y) (dist x' y'),
    dist_triangle4 (dist (F i x) (F i y)) (dist (F i x') (F i y')) (dist x' y') (dist x y)]

section w554195
variable {L' : Type*} [w694147 L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L')
  (w573381 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem w754229 (S : L) {y : w560912 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => w530770 (v777704 (f i S)) (v470658 (f i) (w573381 i) (ht i) y) - w530770 (v777704 S) y) l (𝓝 0) := by
  refine (w356731 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T))
    (fun i => by simp [w309117 (f i) (w573381 i), w694147.val_bot]) (fun i => by simp [ht i, w573381 i])
    (fun T => by simpa using (lim S T).sub_const (val (S ⊓ T)))).congr fun i => ?_
  rw [w881173, w881173,
    ← integral_sub (w164374 _ _) (w164374 _ _)]
  congr 1; ext a; simp only [w040377, w573381 i S]; ring

private theorem w812482 {x y : w560912 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    Tendsto (fun i => w530770 (v470658 (f i) (w573381 i) (ht i) x) (v470658 (f i) (w573381 i) (ht i) y) - w530770 x y) l
      (𝓝 0) := by
  refine (w634156 hx
    (fun i S => w530770 (v777704 (f i S)) (v470658 (f i) (w573381 i) (ht i) y) - w530770 (v777704 S) y)
    (fun i => by simp [w309117 (f i) (w573381 i), w881173, w694147.val_bot])
    (fun S => w754229 f w573381 ht lim S hy)).congr fun i => ?_
  rw [w447700 (v470658 _ _ _ x), w447700 x y,
    ← integral_sub (w527455 _ _) (w527455 _ _)]
  congr 1; ext a; simp only [w040377, ht i, w259590]; split_ifs <;> ring

theorem w265126 (x y : w560912 L) :
    Tendsto (fun i => w530770 (v470658 (f i) (w573381 i) (ht i) x) (v470658 (f i) (w573381 i) (ht i) y)) l
      (𝓝 (w530770 x y)) := by
  have hn i z : w225675 (v470658 (f i) (w573381 i) (ht i) z) = w225675 z :=
    (w023146 (f i) (w573381 i) (ht i) z z).2
  have hd := w557500 (F := fun i => v470658 (f i) (w573381 i) (ht i))
    (fun i z w => by simpa using (w670827 (f i) (w573381 i) (ht i)).dist_le_mul z w)
    (fun z w hz hw => by
      have h := (((w812482 f w573381 ht lim hz hw).const_mul 2).const_sub
        (dist z w ^ 2)).congr fun i => show _ = dist (v470658 (f i) (w573381 i) (ht i) z)
          (v470658 (f i) (w573381 i) (ht i) w) ^ 2 by simp only [w903466.w530770, hn]; ring
      simpa [Real.sqrt_sq dist_nonneg] using h.sqrt) x y
  exact (((hd.pow 2).const_sub (w225675 x ^ 2 + w225675 y ^ 2)).div_const 2).congr fun i => by
    simp only [w903466.w530770, hn]
end w554195

end w560912
end w357961
