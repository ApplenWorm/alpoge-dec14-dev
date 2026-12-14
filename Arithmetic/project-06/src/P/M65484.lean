module
public import P.M96688

@[expose] public section

namespace w351061

open NumberField Height Module

def w604355 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.w248041 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.w743066 f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.w548865 i⟩) / d ≤
          c * P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end w351061
