module

public import P.M24241

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w159237
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {η l : ℝ}

theorem w486056 {μ : ℝ} (hμ : μ ∈ w247121 η l) : w609296 η l μ = 1 := by simp [w609296, hμ]

theorem w974938 {μ : ℝ} (hμ : μ ∉ w247121 η l) : w609296 η l μ = 0 := by simp [w609296, hμ]

omit [Fact p.Prime] in
theorem w970058 (h : w478944 p η l) : 0 < lo η l := mul_pos (by linarith [h.v596482]) (by linarith [h.w173977])

omit [Fact p.Prime] in
theorem w687288 (h : w478944 p η l) : v579514 η l = lo η l * Real.exp (v489123 η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.w173977]
  rw [v489123, Real.exp_log (div_pos (by linarith [h.w512593]) h1), lo, v579514, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : w052702 p M) (hm : B.m = w099946 p) (h : w478944 p η l) {d : v954643 p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : w485894 p a) (ha' : w485894 p a')
private theorem w499718 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.w122488

private theorem w406935 (μ : ℝ) : (w609296 η l μ : ℝ) ^ 2 = w609296 η l μ := by
  by_cases w : μ ∈ w247121 η l <;> simp [w609296, w]

private theorem w573967 (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (w609296 η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : w247121 η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (w247121 η l))) using 1
  · funext μ; by_cases w : μ ∈ w247121 η l <;> simp_all [w609296, w247121]
  · infer_instance

include hm h in
private theorem w386651 (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * w609296 η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * v489123 η + 2 * A * b * (v579514 η l - lo η l) + b ^ 2 * ((v579514 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.w172837
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (w609296 η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * w609296 η l μ) + b ^ 2 * (μ ^ 2 * w609296 η l μ) ∂B.m :=
    integral_congr_ae ((w499718 B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, w406935]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact w573967 B _ _ | exact (w573967 B _ _).add (w573967 B _ _)

include hm h hd ha ha'
theorem w602950 (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * w609296 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * v489123 η + 2 * A * b * (v579514 η l - lo η l) + b ^ 2 * ((v579514 η l ^ 2 - lo η l ^ 2) / 2) :=
  (w893645 B ha ha' hd).trans (w386651 B hm h _ A b e)

omit ha' in
theorem w181500 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * w609296 η l μ) :
    w225675 (B.F a d) ^ 2 =
      A ^ 2 * v489123 η + 2 * A * b * (v579514 η l - lo η l) + b ^ 2 * ((v579514 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← w206583, B.w418773 ha ha hd, ← w386651 B hm h _ A b e]
  simp only [sq]

theorem w153329 {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * w609296 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(v489123 η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * v489123 η := by
    rw [w893645 B ha ha' hd, ← h.w172837.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using w573967 (η := η) (l := l) B 0 (c ^ 2))
      ((w499718 B).mono fun μ hμ => ?_)
    dsimp only
    rw [← w406935, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def w991658 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def w942415 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem w144198 (hγ : w485894 p γ) (k : ℕ) : w485894 p (w991658 k γ) :=
  ((w485894.const (k : ℝ≥0)).mul hγ).v121055 measurable_real_toNNReal

theorem w336957 (hγ : w485894 p γ) : w485894 p (w942415 γ) :=
  w485894.v011996.v371112 (hγ.1 (measurableSet_singleton 0).compl)

theorem w075148 (h : γ μ = 0) : w991658 k γ μ = 0 ∧ w942415 γ μ = 0 := by
  simp [w991658, w942415, h]

theorem w850323 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (w991658 k γ μ : ℝ) = k * γ μ - μ ∧ (w942415 γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [w991658, NNReal.coe_sub le, h0.le], by simp [w942415, hγ, h0.le]⟩

end w357961.w534253.w357961.w080701.w159237
