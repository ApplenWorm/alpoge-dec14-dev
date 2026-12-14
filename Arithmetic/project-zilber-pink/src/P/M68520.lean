module
public import P.M55297

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783

namespace w905965

private lemma w024222 {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : ℂ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end w905965

theorem w916947 : w905965 := by
  intro s N K m hK hN
  have w220495 : ∀ σ : Equiv.Perm (Fin s),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤ ∏ i, K * m i := by
    intro σ
    rw [w905965.w024222, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hN (σ i) i)
  calc ‖N.det‖ = ‖∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin s), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i, K * m i := Finset.sum_le_sum fun σ _ => w220495 σ
    _ = s.factorial * K ^ s * ∏ a', m a' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

end w439130.v262029.w988133.v625783
