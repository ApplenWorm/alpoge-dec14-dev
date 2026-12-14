import P.M81945

noncomputable section

namespace w439130.w705092

def w166840.w080773 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : w166840 X n) (y : X → w209440 k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.w650034 σ →
  (∃ N e u, w209440.w887255 (y ∘ σ) N e u ∧ ¬w209440.w519440 u ∧ w253765 σ ψ (e / N) ∧
    (e = 0 → (u 0).v645707 → w253765 σ θ 0)) ∧
  (w253765 σ θ 0 → ∃ N u, w209440.w887255 (y ∘ σ) N 0 u ∧ ¬w209440.w519440 u ∧ (u 0).v645707)

def w279173 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n)
  (y : X → w209440 k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).w767388) →
    U.w080773 y ψ θ → ∃ A : v298554 X, A.v225917 U ψ ∧ A.w768802 U θ

end w439130.w705092
