import P.M62577
import P.M92642

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w842788.v083320
open Fintype (card)

theorem w474063 : w257444 := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA w370961 hreg
  have hz : ∀ k, w913216 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using w774510 (w := w) (ζ k)
    · exact w038755 1
  have w721131 := hreg.2.2 l
  unfold w156643.v724479 at w721131
  have w671926 : w439130.V.w930919 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at w721131; exact w721131 rfl
  have hB0 : w439130.V.w930919 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at w721131; exact w721131 rfl
  have w129952 := w326829 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (w318795 c t φ hφ w370961 hA)
  have w374189 := w326829 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (w318795 c t φ hφ w370961 hB)
  have hsA := w993932 𝒮 c t ϑ _ φ hφ hz w370961 hA hW hreg.2.1
  have hsB := w993932 𝒮 c t ϑ _ φ hφ hz w370961 hB hW hreg.2.1
  have key := w986659 (w774510 (w := w) i)
    (w257147 (w770396 hsA w129952 w671926) (w770396 hsB w374189 hB0))
  refine w326829 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end w439130.v262029.v819083.w623282
