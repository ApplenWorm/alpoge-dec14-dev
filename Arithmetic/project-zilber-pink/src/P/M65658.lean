import P.M71003
import P.M98351
import P.M33949

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

abbrev w882117 (A : v166225) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.v132842 ℓ).T.tov747052.Sub Unit

instance (A : v166225) : IsModularLattice (w882117 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : v166225}

def w386586 (S : A.M.Sub Unit) : w882117 A := (S, fun ℓ => A.B.w199037 ℓ S)

namespace w882117

def index (a : w882117 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.v132842 ℓ).T.rel (A.B.w199037 ℓ a.1) (a.2 ℓ)

structure w767388 (a : w882117 A) : Prop where
  word : A.v968609 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.w199037 ℓ a.1
  fin : w766327 (index a)

end w882117

def w839409 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : w882117 A :=
  v631890.conv r (fun j => w386586 (Y j)) (fun j => w386586 (Z j)) i

end w439130.w906888.v602443.w232644
