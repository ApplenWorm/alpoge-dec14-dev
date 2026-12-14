import P.M73592

namespace w439130.w680124

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328

def w064727 (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), w440010 Z Y →
    (∀ P, v992012 g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : w379801 N) (ι : X.K →+* K), ι ∘ X.x = Z ∘ π → t ≤ X.n →
      w776944 ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), w536890 (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def v693855 : Prop := w064727 fun g => ack 21 (g + 5)

end w439130.w680124
