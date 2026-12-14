import P.M89658
import P.M65945
import P.M88122
import P.M10674

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560

theorem w323194 : w767825 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu w305471 close w681197
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have w575353 : 0 ≤ r := hr ▸ w603083 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.v132842 q).b (t • x) n = t * (A.v132842 q).b x n := fun t x n => by
    rw [← (A.v132842 q).w110835 t 0, w560912.w352774]
  have w994276 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.v132842 q).b x ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) - (A.v132842 q).b x' ((A.v132842 q).v885041 ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.v132842 q).w453492 x x').2.2.2.2 _ v887503.o ((A.v132842 q).w453492 ((m : ℝ≥0) • y) x).2.1 (A.v132842 q).w464316
    rw [(A.v132842 q).w206923, (A.v132842 q).w206923, sub_zero, sub_zero, (A.v132842 q).w128974, w560912.w500733, w889675, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((w560912.w473092 hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.v132842 q).b (u i) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) := fun i => by
    have norm : w225675 (g i • y).w219048 = r := by
      rw [← hr, ← (A.v132842 q).w128974, ← (A.v132842 q).w128974, show (A.v132842 q).v885041 (g i • y) = g i • (A.v132842 q).v885041 y from
        (A.w504797 q (g i) y y v887503.o).1, ← _root_.dist_smul (g i) ((A.v132842 q).v885041 y), (A.w713460 q (g i) v887503.o).2]
    have own := ((A.v132842 q).w429547 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have w043798 := (abs_le.1 (E.v307400.w569390 (A.v132842 q) (g i • y) ((A.v132842 q).v885041 ((m : ℝ≥0) • y))
      ((A.v132842 q).v885041 ((m : ℝ≥0) • g i • y)))).1
    rw [w560912.w500733, w659468, w206583, norm, NNReal.coe_natCast] at own
    rw [norm] at w043798
    have low : m * (r ^ 2 - δ * r) ≤ (A.v132842 q).b (g i • y) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (w305471 i) w575353]
    have := (abs_le.1 (w994276 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have w351979 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w351979
  have fibre := (abs_le.1 (w994276 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.v132842 q).b h ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) - ∑ i, (A.v132842 q).b (u i) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left w681197 (∑ i, c i).coe_nonneg]
  simp only [v166225.w781854, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end w439130.w906888.w682013.v992012
