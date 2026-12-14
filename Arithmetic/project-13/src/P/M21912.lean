import P.M85545

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w461137
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w230433 : Prop :=
  ∀ (A : v166225) (S S' : A.M.Sub Unit), A.v968609 S → A.v968609 S' →
    A.v957260 S + A.v957260 S' + A.B.v759745 S S' - 4 ≤ A.v957260 (S ⊔ S') + A.v957260 (S ⊓ S')

def w497794 : Prop :=
  ∀ (A : v166225) (S S' : A.M.Sub Unit), A.v968609 S → A.v968609 S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.w640768 ℓ S S'

def w760073 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.v968609 S → A.v968609 S' →
    A.B.w689796 q S n + A.B.w689796 q S' n - A.B.w640768 q S S' ≤ A.B.w689796 q (S ⊔ S') n + A.B.w689796 q (S ⊓ S') n

def w940996 : Prop :=
  ∀ (A : v166225) (y : A.M.F) (R : ℕ), w904492.w327685 y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end w439130.w906888.v602443.w461137
