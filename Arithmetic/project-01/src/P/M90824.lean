import Mathlib
set_option autoImplicit false
namespace w675311.w776185.w456837
open Filter Topology Finset
section
variable {A : Type} [Ring A] {p : ℕ → A} (h : ∀ j k, p j * p k = if j = k then p k else 0)
include h
theorem w548667 (k j : ℕ) : (∑ i ∈ range k, p i) * p j = if j < k then p j else 0 := by
  simp [sum_mul, h]
theorem w511031 {k l : ℕ} (c : l ≤ k) : (∑ i ∈ range k, p i) * ∑ i ∈ range l, p i = ∑ i ∈ range l, p i := by
  rw [mul_sum]
  exact sum_congr rfl fun i m => by rw [w548667 h, if_pos ((mem_range.1 m).trans_le c)]
omit h in
theorem v817048 {X : A} (z : p 0 * X = 0) (s : ∀ k, p (k + 1) * X = X * p k) (k : ℕ) : (∑ i ∈ range (k + 1), p i) * X = X * ∑ i ∈ range k, p i := by
  rw [sum_range_succ', add_mul, z, add_zero, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => s i
theorem w683382 {X : A} (z : p 0 * X = 0) (s : ∀ k, p (k + 1) * X = X * p k) (k : ℕ) :
    (1 - ∑ i ∈ range (k + 1), p i) * X * ∑ i ∈ range (k + 1), p i = X * p k := by
  rw [sub_mul, one_mul, v817048 z s, sub_mul, mul_assoc, sum_range_succ, mul_add (∑ i ∈ range k, p i), w511031 h le_rfl, w548667 h, if_neg (lt_irrefl k), add_zero, mul_add,
    add_sub_cancel_left]
theorem w319538 {X G D : A} (z : p 0 * X = 0) (s : ∀ k, p (k + 1) * X = X * p k) (k : ℕ) (g : (∑ i ∈ range k, p i) * G = G)
    (d : (1 - ∑ i ∈ range k, p i) * D = (1 - ∑ i ∈ range k, p i) * X * G) : (∑ i ∈ range (k + 1), p i) * D = D := by
  have e : (1 - ∑ i ∈ range (k + 1), p i) * (1 - ∑ i ∈ range k, p i) = 1 - ∑ i ∈ range (k + 1), p i := by
    rw [mul_sub, mul_one, sub_mul, one_mul, w511031 h k.le_succ, sub_self, sub_zero]
  have q : (1 - ∑ i ∈ range (k + 1), p i) * D = 0 := by
    rw [← e, mul_assoc, d, ← mul_assoc, ← mul_assoc, e, sub_mul, one_mul, v817048 z s, sub_mul, mul_assoc, g, sub_self]
  rw [sub_mul, one_mul, sub_eq_zero] at q
  exact q.symm
end
theorem sym {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {G H : B → A} {s : B}
    (g : ContDiffAt ℂ 2 G s) (h : DifferentiableAt ℂ H s) (e : ∀ᶠ t in 𝓝 s, ∀ w, H t * fderiv ℂ G t w = fderiv ℂ G t w) (v w : B) :
    fderiv ℂ H s v * fderiv ℂ G s w = fderiv ℂ H s w * fderiv ℂ G s v := by
  have d := ((g.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have q : ∀ v w, H s * fderiv ℂ (fderiv ℂ G) s v w + fderiv ℂ H s v * fderiv ℂ G s w = fderiv ℂ (fderiv ℂ G) s v w := fun v w => by
    have k := (ContinuousLinearMap.apply ℂ A w).hasFDerivAt.comp s d
    exact DFunLike.congr_fun ((h.hasFDerivAt.mul' k).unique (k.congr_of_eventuallyEq (e.mono fun t ht => ht w))) v
  have y := g.isSymmSndFDerivAt (by simp) v w
  exact add_left_cancel ((q v w).trans (by rw [y]; exact (q w v).symm))
end w675311.w776185.w456837
