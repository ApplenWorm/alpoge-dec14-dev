import P.M53980
import P.M68678

noncomputable section
namespace w439130.w559789
open w439130.w469703 w439130.w057554

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def w710782 (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def w514921 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : v930451 D z c), v961944 z c η Φ → H.w077896 η →
  w440473 z c η → ∀ a, w231743 c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, w668408 c a ρ → w710782 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (w231743 c a → w710782 (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, w231743 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def v175688 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → v090508 2 w δ → Odd (w875373 (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → w710782 t A B C w → w702175 w δ (lift t A B C δ)
def w567971 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : v420879 l D), A.w514595 → v078632 D → w493529 D

def w231898 : Prop := w790453 → w514921 → v175688 → w567971
def w014828 : Prop := w553869 → v827334 → w209990 → w807461 → w786986 → w567971 → w656702

end w439130.w559789
