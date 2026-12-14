module
public import P.M52630

@[expose] public section

noncomputable section

namespace w439130.w611278

private lemma w210414 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : w935068 g M ≃ w935068 g M} {ε : w935068 g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * w667951 M τ (σ c) = 0) (c : w935068 g M) :
    w667951 M τ c = 0 := by
  have w713276 : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left w713276

theorem w983861 : w064101 := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb w573381 hκ
  subst hκ
  have h : ∀ c, ε c * w667951 M τ (σ c) = 0 := fun c => by
    simpa using congrFun w573381 c
  have hsup : (⨆ c, ‖w667951 M τ c‖) = 0 := by
    simp only [w210414 hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end w439130.w611278
