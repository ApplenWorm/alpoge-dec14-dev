import P.M60383

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w292158 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    w212787 (fun ℓ => A.B.v345744 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.w098372 (fun P => dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.v345744 ℓ y z) ∧
    A.w098372 (fun P => w530770 (A.w420401 P y) (A.w420401 P z) - w530770 y z) (fun ℓ => 4 * R * A.B.v345744 ℓ y z)

def w161873 : Prop :=
  ∀ (A : v166225) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    w212787 (fun ℓ => A.B.w640768 ℓ U U') (4 - A.v957260 U - A.v957260 U') ∧
    A.v957260 U + A.v957260 U' - 4 ≤ A.v957260 (U ⊔ U') ∧ A.v957260 U + A.v957260 U' - 4 ≤ A.v957260 (U ⊓ U') ∧
    A.w098372 (fun P => w919496.v560712 (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U'))
        (fun ℓ => A.B.w640768 ℓ U U') ∧
    A.w098372 (fun P => w919496.v560712 (A.v040221 P (U ⊓ U')) (A.v040221 P U ⊓ A.v040221 P U'))
        (fun ℓ => A.B.w640768 ℓ U U')

def w220848 : Prop :=
  ∀ (A : v166225) (y : A.M.F) (R : ℕ) (l : ℤ), A.w152852 y → w904492.w327685 y R → -A.v957260 (y.step l) ≤ A.D y

def w113662 : Prop :=
  ∀ (A : v166225) (y : A.A₀.M.F) (R : ℕ), A.A₀.w152852 y → w904492.w327685 y R → A.v011500 R (A.d₀.D y) (A.B.w236950 y)

end w439130.w906888.v602443
