module
public import P.M08333

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606.w839857
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w990052 (v : FinitePlace K) : 0 < w131120 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold w131120
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem w100098 {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
    (w461042 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (w289223 (w911996.w539137 L T w254510 w461042) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, w131120 v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (w131120 v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (w990052 v), zpow_neg, zpow_natCast]

end w439130.v447140.v804606.w839857
