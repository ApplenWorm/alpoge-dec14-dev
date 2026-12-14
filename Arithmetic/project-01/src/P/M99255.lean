import P.M65658
import P.M03082

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w133264 : Prop :=
  ∀ A : v166225, (∀ S : A.M.Sub Unit, A.v968609 S → w882117.w767388 (w386586 S)) ∧
    ∀ a b : w882117 A, w882117.w767388 a → w882117.w767388 b → w882117.w767388 (a ⊔ b) ∧ w882117.w767388 (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (w882117.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (w882117.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (w882117.index a ℓ).toReal + ∑' ℓ, w ℓ * (w882117.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.w640768 ℓ a.1 b.1

def w475358 : Prop :=
  ∀ (A : v166225) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, v631890.w937865 r Y → v631890.w937865 r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.v968609 (Y j) ∧ A.v968609 (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.v968609 S → A.v968609 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.w640768 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (w882117.index (w839409 r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (v631890.conv r Y Z i)

def w119088 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → w510657 y δ R → w510657 z δ R →
    A.B.v345744 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def w665351 : Prop :=
  ∀ (A : v166225) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.w152852 y → A.w152852 z → w510657 y δ R → w510657 z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.v968609 S → A.v968609 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.w640768 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.v345744 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def w240044 : Prop :=
  ∀ (A : v166225) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.w152852 y → A.w152852 z → w510657 y δ R → w510657 z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.v132842 ℓ).w907786 n = 0 →
      (A.v132842 ℓ).b y n + (A.v132842 ℓ).b z n - A.B.v345744 ℓ y z ≤ (A.v132842 ℓ).b (y ⊞₂ z) n

end w439130.w906888.v602443.w232644
