module
public import P.M03204

@[expose] public section

namespace w387988

open Real UpperHalfPlane

def w565765 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), w336002 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, w558251 c τ x * (starRingEnd ℂ) (w558251 c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖w558251 c' τ x‖ ^ 2)

def w067101 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), w336002 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖w558251 c τ (a * x)‖ * ‖w558251 c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖w558251 c' τ x‖ ^ 2)

def w127568 : Prop :=
  w412508 → w565765 → w067101 → w185614

end w387988
