module

public import P.M88222

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w080701.w499768
open w354910
variable {p : ℕ} [Fact p.Prime]

theorem w639389 {l : ℝ} (hl : 0 < l) :
    {μ | w747087 p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : w747087 p l μ = l)
  rw [w404608 hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans w459553).ne')]

theorem w238115 (m : Measure ℝ) [IsFiniteMeasure m] :
    {l : ℝ≥0 | ¬w030636 p m l}.Countable := by
  have hS := Measure.countable_meas_level_set_pos (μ := m) measurable_id
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ =>
    hS.preimage (f := fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) fun a b h =>
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans w459553).ne') h)))
    |>.mono fun l hl => ?_
  rcases eq_or_ne l 0 with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn => hl ⟨pos_iff_ne_zero.2 h0,
    measure_mono_null (w639389 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)))
      (measure_iUnion_null fun n => by simpa using hn n)⟩))

def w429784 (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * w057002 p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * w057002 p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * w057002 p l μ ^ 2)) / ε

theorem w415919 {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ)
    (h : w747087 p l μ ≠ l) :
    Tendsto (fun ε => w429784 p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have w305471 : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, w747087 p (f ε) μ = w747087 p l μ := fun f hf h0 => by
    have := (NNReal.continuous_coe.comp hf).tendsto 0
    rw [Function.comp_apply, h0] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually
      (w807710 (NNReal.coe_pos.2 hl) hμ h)
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 => ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  have w974735 : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, w747087 p (l + ε * g : ℝ≥0) μ = w747087 p l μ :=
    w305471 _ (by fun_prop) (by simp)
  have hdn : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, w747087 p (l - ε * g : ℝ≥0) μ = w747087 p l μ :=
    w305471 _ (by fun_prop) (by simp)
  filter_upwards [w974735, hdn, hs, self_mem_nhdsWithin] with ε w974735 hdn hs hε
  simp only [w429784, w935060]
  rw [w974735, hdn, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 (show 0 < ε from hε)).ne']
  ring

theorem w672566 (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) :
    |w429784 p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hg' : (ε : ℝ) * g ≤ ε * C :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |w057002 p t μ ^ 2 - w057002 p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε :=
    fun t h₁ h₂ => (w512958 l.coe_nonneg t.coe_nonneg hμ).trans <| by
      calc _ ≤ ((p + 1) / 2 : ℝ) ^ 2 * ((2 * l + C) * (ε * C)) := by gcongr
        _ = _ := by ring
  have w974735 := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [w429784, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at w974735 hdn ⊢
  constructor <;> linarith [w974735.1, w974735.2, hdn.1, hdn.2]

theorem w617920 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : w030636 p m l) (γ : w354910 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).w617790 m +
      ((const l).v412161 (γ.smul ε)).w617790 m - 2 * (const (p := p) l).w617790 m) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hint (ε : ℝ≥0) : Integrable (fun μ => w429784 p l (γ.1 μ) ε μ) m :=
    (((w729498 h ((const l).add (γ.smul ε))).add
      (w729498 h ((const l).v412161 (γ.smul ε)))).sub
        ((w729498 h (const l)).const_mul 2)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := m)
    (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => w429784 p l (γ.1 μ) ε μ) (f := fun _ => 0)
    (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (hint ε).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε =>
      (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ =>
        w672566 l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬w747087 p l μ ≠ l} = 0),
        (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h)] with μ hk hμ
      exact w415919 hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε => ?_
  have w181496 := w729498 h ((const l).add (γ.smul ε))
  have w463762 := w729498 h ((const l).v412161 (γ.smul ε))
  have i₀ := w729498 h (const (p := p) l)
  simp only [w429784]
  rw [integral_div, integral_sub, integral_add]
  all_goals first | exact w181496 | exact w463762 | exact i₀.const_mul 2 | exact w181496.add w463762 |
    (simp only [w192710, integral_const_mul]; rfl)

end w357961.w080701.w499768
