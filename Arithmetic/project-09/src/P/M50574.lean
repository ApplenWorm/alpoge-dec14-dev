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
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem w603083 (x : X) : 0 ≤ w225675 x := dist_nonneg

theorem w986523 : w225675 (0 : X) = 0 := dist_self _

theorem w889675 (a : ℝ≥0) (x : X) : w225675 (a • x) = a * w225675 x := by
  rw [w225675, w225675, ← w889043, v171606]

theorem w044525 (x y : X) : w530770 x y = w530770 y x := by rw [w530770, w530770, dist_comm, add_comm]

theorem w206583 (x : X) : w530770 x x = w225675 x ^ 2 := by simp [w530770]

theorem w087532 (x : X) : w530770 x 0 = 0 := by simp [w530770, w225675]

theorem w468558 (x : X) : w530770 0 x = 0 := by rw [w044525, w087532]

theorem v758105 (x y : X) : dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y := by rw [w530770]; ring

theorem w620398 {x y : X} (h : w225675 x ^ 2 + w225675 y ^ 2 ≤ 2 * w530770 x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [v758105]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem v984805 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← w889043, ← w373261]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem w691653 (a : ℝ≥0) (x y : X) : w530770 (a • x) (a • y) = a ^ 2 * w530770 x y := by
  rw [w530770, w530770, w889675, w889675, w889043]; ring

end Metric

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w773943 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • w281695 x y t = w281695 (a • x) (a • y) t := by
  refine w626702 ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [w889043, w889043, w525881 x y ht]; ring
  · rw [w889043, w889043, w038080 x y ht]; ring

theorem w470549 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    w281695 (a • x) (b • x) t = c • x := by
  refine (w626702 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [w373261, w373261, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [w373261, w373261, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem w976422 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : w281695 0 x t = t • x := by
  have := w470549 x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem w882528 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * w530770 x y ≤ w530770 (a • x) y := by
  have h := w773463 0 x y (t := a) ⟨a.2, ha⟩
  rw [w976422 x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [w530770, w530770, w889675]
  simp only [w225675]
  linarith

theorem w770873 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : w530770 (a • x) y = a * w530770 x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', w468558]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (w882528 ha x y)
  have h := w882528 ha y (a • x)
  rw [w691653, w044525 y, w044525 y] at h
  linarith

theorem w126598 (a : ℝ≥0) (x y : X) : w530770 (a • x) y = a * w530770 x y := by
  rcases le_total a 1 with ha | ha
  · exact w770873 ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := w770873 (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem w659468 (a : ℝ≥0) (x y : X) : w530770 x (a • y) = a * w530770 x y := by
  rw [w044525, w126598, w044525]

theorem w335579 (a b : ℝ≥0) (x y : X) : w530770 (a • x) (b • y) = a * b * w530770 x y := by
  rw [w126598, w659468, mul_assoc]

theorem w900554 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem w135531 (z : X) : w496661 (w530770 z) := fun x y t ht => by
  refine sub_nonpos.1 (w900554 (C := ((1 - t) * w225675 x ^ 2 + t * w225675 y ^ 2 - t * (1 - t) * dist x y ^ 2
    - w225675 (w281695 x y t) ^ 2) / 2) fun T => ?_)
  have h := w773463 x y (T • z) ht
  simp only [v758105 (T • z), w126598] at h
  linarith

theorem w053076 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w225675 (w281695 x y t) ^ 2 = (1 - t) ^ 2 * w225675 x ^ 2 + t ^ 2 * w225675 y ^ 2 + 2 * t * (1 - t) * w530770 x y := by
  have hxy := v758105 x y
  apply le_antisymm
  · have h := w773463 x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [w225675] at h ⊢
    linarith
  · have h₁ := w135531 x x y t ht
    have h₂ := v758105 x (w281695 x y t)
    rw [w525881 x y ht, mul_pow, hxy] at h₂
    rw [w206583] at h₁
    linarith

end w357961.w903466.w539883
