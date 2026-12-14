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

theorem w449361 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.tow678855.v001272, τ.bound ≤ ε ∧
      ∀ x, w530770 x (W.K Z (w308083 o t)) - ε * w225675 x ≤ τ.w464261 x := by
  set N := w225675 (W.K Z (w308083 o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, w573381, w974297, w057364⟩ := w261963.w481041 N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, w197232, hg⟩ := w261963.w755088 W h o ht (by positivity : 0 < ε / 4) w573381
  have w495259 := w261963.w401384 (Nat.cast_nonneg τ.m) w573381 hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [w678855.v001272.bound, w197232]
    nlinarith [mul_le_mul_of_nonneg_right w495259 (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right w974297 (dist_nonneg : 0 ≤ w225675 x)]

theorem w616899 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    (x : W.X) : w530770 x (W.K Z (w308083 o t)) ≤ W.D x := by
  have hx : 0 ≤ w225675 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.w449361 h o ht (ε := δ / (2 * (w225675 x + 1))) (by positivity)
  have := W.w343230 τ x
  have : δ / (2 * (w225675 x + 1)) * w225675 x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end w370565
end w357961.w075803
