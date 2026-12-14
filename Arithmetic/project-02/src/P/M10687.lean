import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w422505

theorem w399216 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have w795580 : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

end w422505

theorem w422505 : w816080 := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, w471291, hr, w573381⟩ => ?_⟩
  · rw [w422505.w399216 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [w422505.w399216 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) w471291
    · rw [w422505.w399216 G e hG, w422505.w399216 H e hH, w573381,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end w439130.w691679
