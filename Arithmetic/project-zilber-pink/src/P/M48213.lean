module
public import P.M84769

@[expose] public section

noncomputable section

namespace w439130.w611278

private lemma w062195 {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : w935068 g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (w394419 : ∀ c c', w244907 M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', w244907 M N c c' ∧ w667951 M τ c' ≠ 0)
    (w365541 : ∀ c, w667951 M τ' c = κ * ε c * w667951 M τ c)
    (w031074 : w667951 M τ' = lam • w667951 M τ) (c : w935068 g M) :
    ε c = lam / κ := by
  obtain ⟨c', w626819, w713276⟩ := hnz c
  have h1 := w365541 c'
  rw [w031074, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ w713276 h1
  rw [w394419 c c' w626819, h2, mul_div_cancel_left₀ _ hκ]

theorem w944350 : w028288 := by
  intro w365541 hnz g N hN
  obtain ⟨K, hK, hKM⟩ := w365541 g N hN
  refine ⟨K, hK, fun M hM w809960 w169734 γ τ hγ hcong hτ w031074 => ?_⟩
  obtain ⟨ε, -, w394419, hκ⟩ := hKM M hM w809960 w169734 γ hγ hcong
  obtain ⟨lam, w605702, w094387⟩ := w031074
  obtain ⟨κ, w336326, w214775⟩ := hκ τ hτ
  have w686919 : ∀ c, ε c = lam / κ := w062195 w336326 w394419
    (fun c => hnz g N M τ c hN hM w169734 hτ) w214775 w094387
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨w095927, w243645, w683067⟩ := hκ σ hσ
  refine ⟨w095927 * (lam / κ), mul_ne_zero w243645 (div_ne_zero w605702 w336326), ?_⟩
  funext c
  rw [w683067 c, w686919 c, Pi.smul_apply, smul_eq_mul]

end w439130.w611278
