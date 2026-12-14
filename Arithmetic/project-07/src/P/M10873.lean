module
public import P.M16056

@[expose] public section

noncomputable section
namespace w387988.w897473
open Finset

private lemma w614255 {M : Type} [Fintype M] (μ : M → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i)
    (hν : 0 < ν) (hθ : 0 < θ) (α : M → ℤ) (ρ : ℝ) (l : ℕ) :
    0 < θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ :=
  mul_pos (mul_pos (pow_pos hθ l) (prod_pos fun i _ => zpow_pos (hμ i) (α i)))
    (Real.rpow_pos_of_pos hν ρ)

private lemma w260167 {M : Type} [Fintype M] (μ : M → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i)
    (hν : 0 < ν) (α β : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) :
    θ ^ (l + l') * (∏ i, μ i ^ (α + β) i) * ν ^ (ρ + ρ') =
      (θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) * (θ ^ l' * (∏ i, μ i ^ β i) * ν ^ ρ') := by
  have w728137 : ∏ i, μ i ^ (α + β) i = (∏ i, μ i ^ α i) * ∏ i, μ i ^ β i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hμ i).ne']
  rw [pow_add, w728137, Real.rpow_add hν]
  ring

theorem w459670 : w777889 := by
  intro F M _ _ _ L w μ ν θ hμ hν hθ hw hinv
  have w221587 : 0 < ν := one_pos.trans_le hν
  have w965683 : 0 < θ := one_pos.trans_le hθ
  have hpos := w614255 μ ν θ hμ w221587 w965683
  refine ⟨{ V := fun α ρ l => {a | w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ}
            mono := ?_, zero_mem := ?_, one_mem := ?_, neg_mem := ?_, add_mem := ?_
            mul_mem := ?_, inv_mem := ?_ }, fun _ _ _ _ => Iff.rfl⟩
  · intro α ρ ρ' l l' hρ hl a ha
    refine (Set.mem_ofPred_eq ▸ ha).trans ?_
    have hP : 0 < ∏ i, μ i ^ α i := prod_pos fun i _ => zpow_pos (hμ i) (α i)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ hl) hP.le)
      (Real.rpow_le_rpow_of_exponent_le hν hρ) (Real.rpow_pos_of_pos w221587 _).le
      (mul_pos (pow_pos w965683 _) hP).le
  · intro α ρ l
    simp only [Set.mem_ofPred_eq, map_zero]
    exact (hpos α ρ l).le
  · simp
  · intro α ρ l a ha
    simpa only [Set.mem_ofPred_eq, map_neg_eq_map] using ha
  · intro α ρ l a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    set B := θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ with hB
    have hsucc : θ ^ (l + 1) * (∏ i, μ i ^ α i) * ν ^ ρ = θ * B := by rw [hB, pow_succ]; ring
    rw [hsucc]
    have hB0 : 0 ≤ B := (hpos α ρ l).le
    rcases hw with hna | h2
    · calc w (a + b) ≤ max (w a) (w b) := hna a b
        _ ≤ B := max_le ha hb
        _ ≤ θ * B := le_mul_of_one_le_left hB0 hθ
    · calc w (a + b) ≤ w a + w b := w.add_le a b
        _ ≤ 2 * B := by linarith
        _ ≤ θ * B := mul_le_mul_of_nonneg_right h2 hB0
  · intro α β ρ ρ' l l' a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, w260167 μ ν θ hμ w221587]
    exact mul_le_mul ha hb (w.nonneg b) (hpos α ρ l).le
  · intro j hj
    rw [Set.mem_ofPred_eq, map_inv₀ (algebraMap ℚ F), map_natCast]
    simpa using hinv j hj

end w387988.w897473
