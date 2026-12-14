module
public import P.M54818
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace w439130.w979832.w552837
open UnitAddTorus MeasureTheory w439130.w979832.w483981

namespace w220665

theorem w194975 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (w289890 d n a) := by
  unfold w289890
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem w785113 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖w289890 d n a t‖ ^ 2 ≤ (w141157 d n).card * w271733 d n a := by
  have h1 : ‖w289890 d n a t‖ ≤ ∑ x ∈ w141157 d n, ‖a x‖ := by
    unfold w289890
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := w141157 d n) (f := fun x => ‖a x‖)
  calc ‖w289890 d n a t‖ ^ 2 ≤ (∑ x ∈ w141157 d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [w271733] using h2

theorem w387709 (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖w289890 d n a t‖ ^ p ≤
      ((w141157 d n).card * w271733 d n a) ^ ((p - 4) / 2) * ‖w289890 d n a t‖ ^ (4 : ℝ) := by
  set r := ‖w289890 d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact w785113 d n a t

end w220665

open w220665 in
theorem w913240 : w220665 := by
  intro p hp d n a
  have hc := w194975 d n a
  have hint : Integrable fun t => ‖w289890 d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => w387709 p hp d n a t)

end w439130.w979832.w552837
