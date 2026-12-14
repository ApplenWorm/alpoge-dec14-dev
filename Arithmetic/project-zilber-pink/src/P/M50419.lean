import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {y b : w295602 D.n ℝ} {w : w295602 D.n ℂ}

theorem w712743 : N.w033972 := fun D ι _ e t y h o' w603763 => by
  have p := w915505 h
  have o : w835098 D.L y e := ⟨o'.w067924, o'.w433116, o'.sl2⟩
  obtain ⟨c⟩ := w240553 (w396750 p) ((w434698 (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.v987712 p _ c Real.exp
  have q := w088258 (w662347 p (w434698 p _) (w434698 p fun i => -(t i - 1)) (o.v674267 p (fun i => Real.log (t i)) _))
  have m := w421469 (w357067 D.L y e fun i => Real.log (t i)) h
  simp only [← (w623490 c).1, Real.exp_neg, Real.exp_log (w603763 _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.w456816 D y *ᵥ e i) = exp (ad D.L ℝ (w357067 D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, w253539, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.w456816 D y = w178655 D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -w357067 D.L y e fun i => -(t i - 1) := by
    rw [w963047, sum_mulVec, w357067, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.w433116 i
    rw [w605519, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.w067924 i j).1, (o.w067924 i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.w067924 i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [w758509, smul_mulVec, this, v054026]; module
  have w570428 := congrArg (w228811 _) (show exp (ad D.L ℝ (w357067 D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(w357067 D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (w357067 D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ w357067 D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← w605519, w605519 (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.v501544, o.v229546 p, o.v750528 p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.w456816 D y = w178655 D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (w603763 i).ne' • w178655 D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (w623947 q).2 <;>
  · rw [w063846.e2, w758509, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← w063846.w046811, w427907, w427907, n1, I_sq]
    simp only [w836294, ← w570428, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end w581521.L
