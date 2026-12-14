module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal ENNReal

public theorem w951813 {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {s : w267866} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : w596148 s v (v489398 w687479 φ x) t) : (t : ℝ≥0∞) ≤ w922246 s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : w596148 s v (v489398 w687479 φ x) t => (t : ℝ≥0∞)) h)

public theorem w597974 : w552716 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (w951813 hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end w439130.w611278.Dual
