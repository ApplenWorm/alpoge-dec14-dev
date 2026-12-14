import P.M20961

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.v274497
open w351061 (ht)

theorem w851720 : w860843 := by
  intro w890221 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have w353262 : ∀ κ, κ.w225876 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := w890221 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S ch.shape
    (d.w546580 ch) (d.w074855 ch) ch.l₁ e d.t w552858.ne_zero hK
    (fun w => w353262 _ (hK.2.1 w).1 _) (fun w => w353262 _ (hK.2.2.1 w).1 _)
  have w513829 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left w513829 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end w439130.w078010
