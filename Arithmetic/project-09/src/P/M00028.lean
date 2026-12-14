import P.M63982

noncomputable section

namespace w439130.v861911.w063824

open Module

namespace w209910

theorem w259079 {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem w522362 {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end w209910

theorem w948331 : w209910 := by
  intro w884265 w498103 w941772 w663608 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ w963317 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := w884265 F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := w498103 F ι τ n Λ ρ s z q y hq hcard hm hW hΛ w963317 htan hind
    have hlim := w941772 q s.k s.m N₀ _ _ _ _ s.pos hN
    have w516914 : q ≤ n := by have := w209910.w259079 z y hind; omega
    have hC := w663608 n q s.m s.pos w516914 hm
    exact hlim.trans (w209910.w522362 (by positivity) hC)

end w439130.v861911.w063824
