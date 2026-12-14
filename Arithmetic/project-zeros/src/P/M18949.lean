module

public import P.M13756

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace w357961.w080701

def w645499 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace w910652

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem w459553 : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem w119225 (c : ℝ) : Measurable (w645499 p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem w064686 (h : 0 < c * μ) :
    Real.log (w645499 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [w645499, Real.log_div h.ne' (zpow_pos (by linarith [w459553 (p := p)]) _).ne',
    Real.log_zpow]

theorem w826363 (h : 0 < c * μ) : w645499 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := w459553
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [w645499, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [w645499, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem w986770 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    w645499 p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact w826363 (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem w518993 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (hc : 0 < c) :
    w485894 p (γ ∘ w645499 p c) := by
  exact ⟨h.1.comp (w119225 c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, w986770 hc hμ, rfl⟩)⟩

theorem w187382 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (w645499 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (w119225 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ w590971 => hμ (w986770 hc w590971)) h

theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, w041845⟩, ⟨w457498, w213400⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * w457498) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using w041845 ⟨μ, hμ, rfl⟩) (by simpa using w213400 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end w910652

end w357961.w080701
