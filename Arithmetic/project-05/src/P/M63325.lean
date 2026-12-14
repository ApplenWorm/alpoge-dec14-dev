module
public import P.M46178

@[expose] public section

noncomputable section

namespace w387988.w533159

open Polynomial Module

private theorem w109864 : Irreducible (X ^ 2 + C 1 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + 1 = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

theorem w272297 : w152890 := by
  set f : ℚ[X] := X ^ 2 + C 1 with hf
  have : Fact (Irreducible f) := ⟨w109864⟩
  let pb := AdjoinRoot.powerBasis w109864.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  have w432456 : AdjoinRoot.root f ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, map_one, eval₂_add, eval₂_X_pow, eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-AdjoinRoot.root f) (by simp [hf, w432456])
  have hσ : σ (AdjoinRoot.root f) = -AdjoinRoot.root f := AdjoinRoot.lift_root _
  have w466155 : σ.comp σ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change σ (σ (AdjoinRoot.mk f (C a))) = AdjoinRoot.mk f (C a)
      simp only [AdjoinRoot.mk_C, σ, AdjoinRoot.lift_of]
    · change σ (σ (AdjoinRoot.mk f X)) = AdjoinRoot.mk f X
      rw [AdjoinRoot.mk_X, hσ, map_neg, hσ, neg_neg]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_,
    (RingEquiv.ofRingHom σ σ w466155 w466155).toRatAlgEquiv, AdjoinRoot.root f, w432456, hσ⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_add_C]

end w387988.w533159
