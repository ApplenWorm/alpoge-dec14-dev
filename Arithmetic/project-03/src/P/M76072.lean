module
public import P.M83363

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial w387988.w897473

def w717923 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → w887255 (X ^ 2 - C f) t y → w030724 k K

def w000768 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      v024771 k t y⁻¹ ∧ v024771 k t (t * y⁻¹)

def w879559 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → w887255 (X ^ 2 - C f) t y → w030724 k K ∧ 2 ≤ w236986 k K

def w678356 : Prop :=
  w861408 → w389901 → w717923 → w000768 → w879559

def w745541 : Prop :=
  w135718 → w879559 → ∀ G : ℕ → ℕ, w174758 G → w254601 (G 7)

end w387988.w623502
