import P.M86019

namespace w439130.w285463
open Module NumberField

def w025196 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → w467316 γ n w140487 ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.w236986 = γ → P.v838020 = n - 1 → w140487 F P ≤ (1 + ε) * P.v579723 + G s

theorem w248856 {G : ℕ → ℕ} (w739387 : w245319 G) : w025196 G := by
  refine fun γ n hn hyp => ⟨w098485 γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := w484908 v452909 w438591 w739387 s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.w160169]

end w439130.w285463
