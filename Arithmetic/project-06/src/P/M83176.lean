module

public import P.M08575

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w159237
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {η l : ℝ}

theorem w486056 {μ : ℝ} (hμ : μ ∈ w247121 η l) : w609296 η l μ = 1 := Set.indicator_of_mem hμ _
theorem w974938 {μ : ℝ} (hμ : μ ∉ w247121 η l) : w609296 η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem w970058 (h : w478944 p η l) : 0 < lo η l := mul_pos (by linarith [h.w079641]) (by linarith [h.w173977])
omit [Fact p.Prime] in
theorem w687288 (h : w478944 p η l) : v579514 η l = lo η l * Real.exp (v489123 η) := by
  have : 0 < 1 - η / 4 := by linarith [h.w173977]
  rw [v489123, Real.exp_log (div_pos (by linarith [h.w512593]) this), v579514, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : w052702 p M) (hm : B.m = w099946 p) (h : w478944 p η l) {d : v954643 p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : w485894 p a) (ha' : w485894 p a')
private theorem w499718 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.w122488
private theorem w573967 (n : ℕ) : Integrable (fun μ => μ ^ n * (w609296 η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (w856684 (p := p) η l).1))) ?_
  filter_upwards [w499718 B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ w247121 η l
  · simpa [w486056 hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [w974938 hw]
include hm h hd ha ha'
theorem w602950 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * w609296 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * v489123 η + 2 * A * b * (v579514 η l - lo η l) + b ^ 2 * ((v579514 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.w172837
  have n₀ : Integrable (fun μ => (w609296 η l μ : ℝ)) B.m := by simpa using w573967 (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (w609296 η l μ : ℝ)) B.m := by simpa using w573967 (η := η) (l := l) B 1
  rw [w893645 B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((w573967 B 2).const_mul _))
  filter_upwards [w499718 B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ w247121 η l
  · rw [w486056 hw, NNReal.coe_one]
    ring
  · simp [w974938 hw]
omit ha' in
theorem w181500 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * w609296 η l μ) :
    w225675 (B.F a d) ^ 2 = A ^ 2 * v489123 η + 2 * A * b * (v579514 η l - lo η l) + b ^ 2 * ((v579514 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [w225675, ← w646749 B hd]
  exact w602950 B hm h hd ha w766684 A b fun μ hμ => by simpa using e μ hμ
theorem w153329 {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * w609296 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(v489123 η) := by
  have n₀ : Integrable (fun μ => (w609296 η l μ : ℝ)) B.m := by simpa using w573967 (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [w893645 B ha ha' hd, ← h.w172837.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [w499718 B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ w247121 η l
  · simp [w486056 hw]
  · simp [w974938 hw]
end Dist

def w991658 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def w942415 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem w144198 (hγ : w485894 p γ) (k : ℕ) : w485894 p (w991658 k γ) := (hγ.smul k).v121055 measurable_real_toNNReal
theorem w336957 (hγ : w485894 p γ) : w485894 p (w942415 γ) :=
  w485894.v011996.v371112 (hγ.1 (measurableSet_singleton 0).compl)
theorem w075148 (h : γ μ = 0) : w991658 k γ μ = 0 ∧ w942415 γ μ = 0 := by simp [w991658, w942415, h]
theorem w850323 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (w991658 k γ μ : ℝ) = k * γ μ - μ ∧ (w942415 γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [w991658, NNReal.coe_sub le, w942415, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end w357961.w080701.w159237
