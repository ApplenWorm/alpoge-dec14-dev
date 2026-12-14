import P.M16327
import P.M29779
import P.M38581

namespace w595962

open w807688 NumberField IntermediateField Finset

def w863521 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := w814108.w032286 (w401342 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def w072227 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  w863521 (w474959 e) fun g => w996782 e C g (w474959 e g)

def w486315 : Prop := ∀ [Primcodable w340002], w196296 →
  ∃ R : (ℕ × ℕ) × w340002 × ℕ → List w965667, Computable R ∧ ∀ (b E : ℕ) (α : w340002) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : w589644 ℚ⟮α⟯, w205631 b n A ∧ w807485 x A) ∧
      ∀ e C, w313156.w299671 e C → w072227 e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : w589644 ℚ⟮α⟯, w205631 b n A → ∃ x ∈ R ((b, E), α, n), w807485 x A

end w595962
