import P.M76228
import P.M30595

set_option autoImplicit false
namespace w399838
open w581521

def w384056 (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def w781627 {n g m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ} (c : w174642.v748001 L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, w384056 s (c.ρ i a b)) ∧ ∀ k a b, w384056 s (c.z k a b)

def w434534 : Prop := ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : w174642.v748001 L J₀ g m), J₀ ∈ w715738 L → v721114 L s → v185394 L J₀ Γ s → w781627 c s → (∃ J ∈ v202846 L J₀, ∀ i, |J i| ≤ s) →
    w931419 L J₀ Γ fun δ => ack 12 (δ + s + 1)

end w399838
