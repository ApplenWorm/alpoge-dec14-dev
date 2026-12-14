module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w925553
open w903466 w560912
variable {L : Type*} [w694147 L]

structure w736887 (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  w241212 : @LowerSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def v764731 (ε : L → ℝ≥0∞) (x : w560912 L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem w038628 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem w323309 {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have w623496 : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [w038628 hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have w766448 : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (w766448 k).aemeasurable, w038628 hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have w907786 : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (w907786 ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum w766448).aemeasurable
  rw [setLAverage_eq, mean, w907786, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (w623496 θ).trans_le hθ⟩

namespace w736887
variable (h : w736887 ε)
include h

theorem v290999 {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => w919496.v560712 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := w919496.v424952 (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.w241212 T c hc)).mono fun _ => le_of_lt)

theorem v929120 (x : w560912 L) : Measurable fun a => ε (x.step a) := by
  let _ := w919496.v424952 (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => w472769 (x.anti e)
  refine h.w241212.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = w919496.v560712 _ _
  rcases le_total a b with e | e
  · rw [w919496.w217093 (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [w919496.w640794, w919496.w217093 (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem w351212 : LowerSemicontinuous (v764731 ε : w560912 L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := w166099 lim
  calc v764731 ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.v290999 ha)
    _ ≤ liminf (fun n => v764731 ε (x (k n))) atTop := lintegral_liminf_le fun n => h.v929120 _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem w466682 (A : ℝ≥0) (x : w560912 L) : v764731 ε (v311397 A x) ≤ v764731 ε x := lintegral_mono fun a => by
  simp only [w664324]
  split_ifs <;> simp [h.bot, h.top]

theorem w048976 (x : w560912 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : w560912 L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ v764731 ε y ≤ v764731 ε x := by
  obtain ⟨n, hn⟩ := ((w829514 x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(v296260 L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(v296260 L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := w323309 (h.v929120 x) hδ
  refine ⟨(x.v189190 _ θ hδ).v311397 n, w884666 x θ hδ n, fun a => ?_, ?_, (h.w466682 _ _).trans hθ⟩
  · rw [w664324]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.v311397 n) ((x.v189190 _ θ hδ).v311397 n)
  have h₂ := (w743507 (L := L) n).dist_le_mul x (x.v189190 _ θ hδ)
  have h₃ := w756577 (θ := θ) hδ x
  have h₄ : η / 2 / (√(v296260 L) + 1) * √(v296260 L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end w736887
end w925553
end w357961
