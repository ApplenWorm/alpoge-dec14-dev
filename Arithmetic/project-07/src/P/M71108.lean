module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def w275742 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))),
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ =
        c • (ψ * (g : Matrix (Fin 2) (Fin 2) (ZMod p)))

end w387988
