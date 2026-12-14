import P.M11260
import P.M99587

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w978240 (A : v166225) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.w199037 ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def w963124 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), w904492.w327685 y R → w904492.w327685 z R →
    A.B.v345744 ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (w978240 A ℓ y z R i).toReal

def w072249 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ) (i : ℤ), A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    (∀ ℓ, w978240 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (w978240 A ℓ y z R i).toReal

def w953738 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    w212787 (fun ℓ => A.B.v345744 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def w937309 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.v129527 →+* v608917 P)) (i : ℤ), A.w152852 y →
    A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    ∑ τ ∈ s, w919496.rel ((A.w420401 ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.w420401 ⟨P, τ⟩ y ⊞₂ A.w420401 ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (w978240 A P y z R i).toReal

def w442791 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.v129527 →+* v608917 P)), A.w152852 y → A.w152852 z →
    w904492.w327685 y R → w904492.w327685 z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂w560912.w663959 (A.w420401 ⟨P, τ⟩ (y ⊞₂ z)) (A.w420401 ⟨P, τ⟩ y ⊞₂ A.w420401 ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.v345744 P y z)

def w779614 : Prop :=
  ∀ (A : v166225) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    A.w098372 (fun P => dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2) (fun ℓ => 8 * R * A.B.v345744 ℓ y z) ∧
    A.w098372 (fun P => w530770 (A.w420401 P y) (A.w420401 P z) - w530770 y z) (fun ℓ => 4 * R * A.B.v345744 ℓ y z)

end w439130.w906888.v602443.Box
