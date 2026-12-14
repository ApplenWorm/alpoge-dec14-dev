module
public import P.M91011

@[expose] public section

namespace w351061

open NumberField

def w069808 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.w248041 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.w743066 f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) ≤ B}.Finite

end w351061
