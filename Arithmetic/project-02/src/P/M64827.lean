import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w654049 : w604894 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.w537204.w482450
  have w779923 := T.w537204.form.w702814 L Ω F t₀ hB X b S M hM β 1
  have w806244 := T.loc.w672110 L Ω F t₀ hB X b
  have w393737 : ∀ i a, M.w393737 X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [w289150.w393737, zpow_one]
    exact (w806244.1 _ _ (w806244.2 S M.tow815563 hM.tow398337 i).1).2 a
  simp only [zpow_one] at w779923
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (w779923 _).1]; exact (w393737 _ a).trans h.2.1,
      by rw [mul_comm, (w779923 _).2.1]; exact (w393737 _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, w915672, -⟩ := T.w537204.w633478 Ω F X x _ (x.w768506 hC.w477299)
    have := (w915672 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.w058150 hC.w633397 (.inr ((T.loc.w083519 L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, w573381, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.v259673, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.w906912 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, w289150.gen, if_pos h] at this
    rw [w289150.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.w093545.mpr hn)
  rw [(T.loc.w140320 L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v w573381) w573381, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end w439130.w893729.Loc
