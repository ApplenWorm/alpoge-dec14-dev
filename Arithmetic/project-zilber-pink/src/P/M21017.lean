module

public import P.M32126

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w645499)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem w119225 (c : ℝ) : Measurable (w645499 p c) :=
  (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)))
theorem w826363 {c μ : ℝ} (h : 0 < c * μ) : w645499 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨(le_div_iff₀ hpos).2 ?_, (div_lt_iff₀ hpos).2 ?_⟩ <;> rw [← Real.rpow_intCast]
  · rw [one_mul, ← Real.le_logb_iff_rpow_le hp h]; exact Int.floor_le _
  · rw [mul_comm (p : ℝ), ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp h]
    exact Int.lt_floor_add_one _
theorem w626233 (n : ℕ) {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : w645499 p ((p : ℝ) ^ n) μ = μ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hμ : 0 < μ := one_pos.trans_le h.1
  have h1 : Real.logb p μ < 1 := by rw [Real.logb_lt_iff_lt_rpow hp hμ, Real.rpow_one]; exact h.2
  have hfl : ⌊Real.logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [Real.logb_mul (by positivity) hμ.ne', Real.logb_pow, Real.logb_self_eq_one hp, mul_one,
      Int.floor_eq_iff]; push_cast; constructor <;> linarith [Real.logb_nonneg hp h.1]
  rw [w645499, hfl, zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]
theorem w485894.w645499 {γ : ℝ → ℝ≥0} (h : w485894 p γ) {c : ℝ} (hc : 0 < c) :
    w485894 p (γ ∘ w645499 p c) := by
  obtain ⟨b, hb⟩ := h.2
  exact ⟨h.1.comp (w119225 c), b, by
    rintro _ ⟨μ, hμ, rfl⟩; exact hb ⟨_, w826363 (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩⟩
omit [Fact p.Prime] in
theorem w485894.v084641 {γ : ℝ → ℝ≥0} (h : w485894 p γ) :
    ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ hb μ hμ => hb ⟨μ, hμ, rfl⟩
omit [Fact p.Prime] in
theorem w485894.v554432 {γ : ℝ → ℝ≥0} (h : w485894 p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, w041845⟩ := h.v084641
  exact MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ
    ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono
      fun μ hμ => by simpa using w041845 μ hμ)
omit [Fact p.Prime] in
theorem w366025 (f : SimpleFunc ℝ ℝ≥0) : w485894 p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
omit [Fact p.Prime] in
theorem w485894.w544966 {γ : ℝ → ℝ≥0} (h : w485894 p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn γ h.1 Set.univ 0 (Set.mem_univ _)
  refine ⟨f, (by simp : ∫ μ, ((γ μ : ℝ) - γ μ) ^ 2 ∂m = 0) ▸
    tendsto_integral_of_dominated_convergence
    (fun μ => (γ μ : ℝ) ^ 2) (fun n => (((f n).measurable.coe_nnreal_real.sub
    h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable) (h.v554432 hm).integrable_sq
    (fun n => ?_)
    (Eventually.of_forall fun μ => ((NNReal.continuous_coe.tendsto _).comp
      (SimpleFunc.tendsto_approxOn h.1 (Set.mem_univ (0 : ℝ≥0)) (x := μ) (by simp))
        |>.sub_const _).pow 2)⟩
  refine Eventually.of_forall fun μ => ?_
  have h' := SimpleFunc.edist_approxOn_le h.1 (Set.mem_univ (0 : ℝ≥0)) μ n
  simp only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, NNReal.dist_eq] at h'
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (γ μ : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h') 2

end w357961.w534253.w357961.w080701
