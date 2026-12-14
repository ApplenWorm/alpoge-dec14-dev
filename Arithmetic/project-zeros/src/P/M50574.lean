module

public import P.M70436
public import P.M03765

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w903466.w539883
open v767560

section Metric
variable {X : Type*} [MetricSpace X] [w903466 X]

theorem v171606 (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [w903466.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem w603083 (x : X) : 0 ≤ w225675 x := dist_nonneg

theorem w986523 : w225675 (0 : X) = 0 := dist_self _

theorem w889675 (a : ℝ≥0) (x : X) : w225675 (a • x) = a * w225675 x := by
  simpa only [w903466.w225675, w357961.w903466.w539883.v171606] using w903466.w889043 a x (0 : X)

theorem w044525 (x y : X) : w530770 x y = w530770 y x := by
  simp [w903466.w530770, dist_comm, add_comm]

theorem w206583 (x : X) : w530770 x x = w225675 x ^ 2 := by
  simp [w903466.w530770]

theorem w087532 (x : X) : w530770 x 0 = 0 := by
  simp [w903466.w530770, w903466.w225675]

theorem w468558 (x : X) : w530770 0 x = 0 := by
  rw [w044525, w087532]

theorem v758105 (x y : X) : dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y := by
  unfold w903466.w530770
  ring

theorem w620398 {x y : X} (h : w225675 x ^ 2 + w225675 y ^ 2 ≤ 2 * w530770 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [v758105 x y, dist_nonneg (x := x) (y := y)])

theorem v984805 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [w903466.w889043, w903466.w373261])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem w691653 (a : ℝ≥0) (x y : X) : w530770 (a • x) (a • y) = a ^ 2 * w530770 x y := by
  unfold w903466.w530770
  rw [w889675, w889675, w903466.w889043]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w773943 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • w281695 x y t = w281695 (a • x) (a • y) t := by
  apply w626702 ht <;>
    simp [w903466.w889043, w525881 x y ht, w038080 x y ht, mul_left_comm]

theorem w470549 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    w281695 (a • x) (b • x) t = c • x := by
  symm
  apply w626702 ht <;> rw [w903466.w373261, w903466.w373261, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem w976422 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : w281695 0 x t = t • x := by
  simpa [w903466.zero_smul'] using
    w470549 x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem w882528 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * w530770 x y ≤ w530770 (a • x) y := by
  have w621878 := w773463 (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [w976422 x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at w621878
  rw [w903466.w530770, w903466.w530770, w889675]
  unfold w903466.w225675
  nlinarith

theorem w770873 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : w530770 (a • x) y = a * w530770 x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [w903466.zero_smul', w468558]
  have h := w882528 ha y (a • x)
  rw [w691653, w044525 y, w044525 y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [w882528 ha x y]

theorem w126598 (a : ℝ≥0) (x y : X) : w530770 (a • x) y = a * w530770 x y := by
  rcases le_total a 1 with h | h
  · exact w770873 h x y
  have e := w770873 (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem w659468 (a : ℝ≥0) (x y : X) : w530770 x (a • y) = a * w530770 x y := by
  rw [w044525, w126598, w044525]

theorem w335579 (a b : ℝ≥0) (x y : X) : w530770 (a • x) (b • y) = a * b * w530770 x y := by
  rw [w126598, w659468, mul_assoc]

theorem w900554 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem w135531 (z : X) : w496661 (w530770 z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * w530770 z x + t * w530770 z y - w530770 z (w281695 x y t)) ≤
      ((1 - t) * w225675 x ^ 2 + t * w225675 y ^ 2 - t * (1 - t) * dist x y ^ 2
        - w225675 (w281695 x y t) ^ 2) / 2 := fun T => by
    have w621878 := w773463 x y (T • z) ht
    simp only [v758105 (T • z), w126598] at w621878
    linarith
  linarith [w900554 key]

theorem w053076 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w225675 (w281695 x y t) ^ 2 =
      (1 - t) ^ 2 * w225675 x ^ 2 + t ^ 2 * w225675 y ^ 2 + 2 * t * (1 - t) * w530770 x y := by
  have w974735 := w773463 x y (0 : X) ht
  simp only [dist_comm (0 : X), ← w903466.w225675.eq_1, v758105 x y] at w974735
  have hp := w135531 (w281695 x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (w135531 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (w135531 y x y t ht) ht.1
  rw [w206583] at hp hx hy
  rw [w044525 y x] at hy
  rw [w044525 (w281695 x y t) x, w044525 (w281695 x y t) y] at hp
  apply le_antisymm <;> nlinarith

end w357961.w903466.w539883
