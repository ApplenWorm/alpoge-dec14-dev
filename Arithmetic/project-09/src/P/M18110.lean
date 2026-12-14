import Mathlib
import P.M67208

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff

namespace w439130.w772194.w187975.w451136

variable {d : ℕ}

open w439130.w772194.w187975.w102929

private theorem w207853 (k : ℕ) (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    homogeneousComponent k (pderiv i P) = pderiv i (homogeneousComponent (k + 1) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hs : (monomial s c).IsHomogeneous s.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hs.pderiv (i := i)), homogeneousComponent_of_mem hs]
    split_ifs with h2 h1 h1
    · rfl
    · have h0 : s.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h0
      subst h0
      simp [monomial_zero']
    · omega
    · simp
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem w270861 (k : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    homogeneousComponent k (∑ j, pderiv j (pderiv j P)) =
      ∑ j, pderiv j (pderiv j (homogeneousComponent (k + 2) P)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w207853, w207853]

private theorem w515943 {h : MvPolynomial (Fin d) ℝ}
    (hh : ∑ j, pderiv j (pderiv j h) = 0) {m : ℕ} (hm : 0 < m) :
    ∑ j, pderiv j (pderiv j (homogeneousComponent m h)) = 0 := by
  rcases Nat.lt_or_ge m 2 with w304552 | w304552
  · obtain rfl : m = 1 := by omega
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← zero_add 1, ← w207853, homogeneousComponent_zero, pderiv_C]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [← w270861, hh, map_zero]

private theorem w310208 {p : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (t : ℝ) (f : Fin d → ℝ) :
    eval (t • f) p = t ^ k * eval f p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hk : s.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hs)
  rw [eval_monomial, eval_monomial, ← hk, Finsupp.degree_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private theorem w053368 (q : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => eval (fun i => x.1 i) q :=
  (MvPolynomial.continuous_eval q).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

theorem w672991 (hd : 0 < d) (h : MvPolynomial (Fin d) ℝ)
    (hh : ∑ j, pderiv j (pderiv j h) = 0) (t : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => (t • x.1) i) h ∂volume.toSphere =
      (volume.toSphere : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).real univ * eval 0 h := by
  set N := h.totalDegree
  have hsplit : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => (t • x.1) i) h =
      ∑ m ∈ Finset.range (N + 1), t ^ m * eval (fun i => x.1 i) (homogeneousComponent m h) := by
    intro x
    have hx : (fun i => (t • x.1) i) = t • fun i => x.1 i := by
      funext i; simp
    conv_lhs => rw [← sum_homogeneousComponent h]
    rw [map_sum, hx]
    exact Finset.sum_congr rfl fun m _ =>
      w310208 (homogeneousComponent_isHomogeneous m h) t _
  simp_rw [hsplit]
  rw [integral_finsetSum _ fun m _ =>
    (show Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        t ^ m * eval (fun i => x.1 i) (homogeneousComponent m h) from
      continuous_const.mul (w053368 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp only [pow_zero, one_mul, homogeneousComponent_zero, eval_C, integral_const, smul_eq_mul]
    rw [eval_zero, constantCoeff_eq]
  · intro m _
    rw [integral_const_mul, w233686 hd _ (Nat.succ_pos m)
      (homogeneousComponent_isHomogeneous _ h) (w515943 hh (Nat.succ_pos m)),
      mul_zero]

end w439130.w772194.w187975.w451136
