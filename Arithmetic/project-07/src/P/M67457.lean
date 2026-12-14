module
public import P.M01572

noncomputable section
namespace w387988.w897473

open MvPolynomial w439130.V

private lemma w948720 {F L A : Type} [Field F] [Field L] (z : v294081 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (w953457 z H).IsHomogeneous n := by
  unfold w953457
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma w803663 {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem w736777 : w657876 := by
  classical
  intro hT G w194282 F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz w341762
  set D₁ := G (g + D₀)
  have w795580 : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (w953457 z (w470916 P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le w341762 hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := w948720 z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact w795580 e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact w803663 R
  · intro v w573381
    have h0 : v = 0 := by
      refine w194282 F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := w573381 _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end w387988.w897473
