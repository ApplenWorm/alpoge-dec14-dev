module

public import P.M26283
public import P.M53224
import P.M13140
import P.M96906

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c) {σ : Type} [Fintype σ]

theorem w449361 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.tow678855.v001272, τ.bound ≤ ε ∧
      ∀ x, w530770 x (W.K Z (w308083 o t)) - ε * w225675 x ≤ τ.w464261 x := by
  set M := w225675 (W.K Z (w308083 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, w573381, hv₁, hv₂⟩ := w261963.w481041 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, w197232, w464261⟩ := w261963.w755088 W h o ht (e := ε / 4) (by positivity) w573381
  refine ⟨τ, ?_, fun x => le_trans ?_ (w464261 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [w678855.v001272.bound, w197232]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact w261963.w401384 τ.m.cast_nonneg w573381 count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem w616899 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    (x : W.X) : w530770 x (W.K Z (w308083 o t)) ≤ W.D x := by
  have hx : 0 ≤ w225675 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, w464261⟩ := W.w449361 h o ht (ε := δ / (2 * w225675 x + 1)) (by positivity)
  have small : δ / (2 * w225675 x + 1) * (2 * w225675 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.w343230 τ x, w464261 x, mul_le_mul_of_nonneg_right bound hx]

end w370565
end w357961.w075803
