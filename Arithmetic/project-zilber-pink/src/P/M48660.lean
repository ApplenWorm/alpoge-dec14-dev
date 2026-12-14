module
public import P.M30832
public import P.M63145
import P.M95866

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace w357961.w560388
open w080701 w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

private theorem w802178 {L : Type} [w694147 L] {y : w560912 L} {c : ℝ≥0}
    (h : y.v008408 = gaussianReal 0 c) : v645707 y := by
  have sq : w225675 y ^ 2 = c := by
    rw [w560912.w748461, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [v645707, h, sq, Real.toNNReal_coe]

theorem w417007 (D : v873289 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, w485894 p (γ α)) :
    v645707 (w381257 Finset.univ fun α => D.w173384 (γ α) (E α)) := by
  set y := w381257 Finset.univ fun α => D.w173384 (γ α) (E α)
  have : IsProbabilityMeasure y.v008408 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((w560912.w501527 y).trans W.mass)⟩
  refine w802178 (w427681 (c := ⟨∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.w997410 hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact w541537 D hγ hE hp h

end w357961.w560388
