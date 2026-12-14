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

theorem w459553 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem w119225 (c : ℝ) : Measurable (w645499 p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem w064686 (h : 0 < c * μ) :
    Real.log (w645499 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := w459553 (p := p)
  rw [w645499, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem w826363 (h : 0 < c * μ) : w645499 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := w459553 (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem w986770 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : w645499 p c μ ∈ Set.Ico (1 : ℝ) p :=
  w826363 (mul_pos hc (one_pos.trans_le h.1))

theorem w518993 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (hc : 0 < c) : w485894 p (γ ∘ w645499 p c) :=
  ⟨h.1.comp (w119225 c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, w986770 hc hμ, rfl⟩)⟩

theorem w187382 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (w645499 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (w119225 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (w986770 hc h')) h

theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : w485894 p γ) (hγ' : w485894 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨w766448, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp w766448).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end w910652
end w357961.w080701
