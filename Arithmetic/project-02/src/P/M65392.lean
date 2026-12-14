import P.M90629
import P.M36082

open w439130.V.w052580

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K}

def w546665.v684650 (Δ : w546665 X) : w733592.w546665 X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.w124439, Δ.homogeneous, Δ.proper⟩

theorem w546665.w985505 (Δ : w546665 X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.w778047 m τ f ↔ Δ.v684650.w778047 m τ f := Iff.rfl

end w439130.w633140
