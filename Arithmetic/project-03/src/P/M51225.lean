module
public import P.M38405
public import P.M04434

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual

open MvPolynomial Filter w597018

namespace w378177

theorem w306198 {σ A : Type} [CommRing A] [Algebra w687479 A] {P : MvPolynomial σ w687479} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end w378177

open w378177 in
public theorem w121442 : w256168 := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (w153919 (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : w598842 M τ z := hz'
  have h0 : w304546 M τ (z ()) (w450659 hM) ≠ 0 := hz.w627943 (hθ _).2 ()
  let F := IntermediateField.adjoin w687479 (Set.range (w597018.w944897 hM τ (z ())))
  let x : w935068 g M → F := fun c => ⟨w597018.w944897 hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d w513159
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := w687479) (f := x) F.val) P
    have w502249 : (fun c => F.val (x c)) =
        fun c => (w304546 M τ (z ()) (w450659 hM))⁻¹ * w304546 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [w502249, w306198 w513159] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      w530351]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, w597018.w011707] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, w597018.w011707] using h) h'
    · intro h
      exact h (z ())

end w439130.w611278.Dual
