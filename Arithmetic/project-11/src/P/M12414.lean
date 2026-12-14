import P.M73054
import P.M81623
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField w439130

theorem w657409 : w930208 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M w513829 hD hz hρ hu hM w354958
  have w456038 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have w532320 : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have w847787 : 0 ≤ J := (Nat.cast_nonneg J₀).trans w513829
  have w058584 : k ≤ 5 * k ^ 2 := by nlinarith
  have w303204 : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, w729626, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (w513829.trans w303204) (hD.trans w303204)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans w058584, fun a => ((hρ i).2.1 a).trans w303204, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans w058584, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (w354958.trans (mul_le_mul (Nat.cast_le.2 w058584) w303204 w847787 (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, w729626, w058584.trans_lt hkp, hσ, fun G hG' =>
    hG G (w759676.w767548 p _ n w058584 hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end w403962.w560503
