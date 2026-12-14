module
public import P.M96688

@[expose] public section

namespace w351061

open NumberField Module

def w617629 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.w248041 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.w743066 f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) ≤ B}.ncard ≤ k

end w351061
