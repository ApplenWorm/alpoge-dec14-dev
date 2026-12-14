module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w724493 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : w669086 f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with w799495
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← w799495] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have w266882 : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [w799495, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have w029106 : (f : ℍ → ℂ) = 0 := by
      rw [← w266882, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [w029106, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra w713276
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact w713276
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, w333658⟩
  exact ⟨ofComplex z, w333658, by rw [ofComplex_apply_of_im_pos hz]⟩

end w387988
