import P.M60383

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w330469 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (g : w354531) (n : A.X q),
      (∀ T, A.v968609 T → A.w389865 q (g • n) (A.w362792 g T) = A.w389865 q n T) ∧
    ∀ y, A.w152852 y → A.w781854 q (g • n) (g • y) = A.w781854 q n y

def w849715 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (n n' : A.X q), (A.v132842 q).w907786 n = 0 → (A.v132842 q).w907786 n' = 0 →
    (∀ T, |A.w389865 q n T - A.w389865 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.w781854 q n y - A.w781854 q n' y| ≤ Real.log q * (w225675 y.w219048 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.w689796 q S n - A.B.w689796 q T n| ≤ √(w919496.v560712 S T) * dist n v887503.o

def w062100 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.v132842 q).w907786 n = 0 →
    A.w781854 q n (x • w560912.v777704 T) = -(x * A.w389865 q n T)

def w410007 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.v132842 q).w907786 n = 0 → 1 ≤ R →
      A.w152852 y →
    A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    A.w781854 q n (y ⊞₂ z) ≤ A.w781854 q n y + A.w781854 q n z + 2000 * R * Real.log (2 * R)

def w919065 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.v968609 S → A.v968609 T → 0 ≤
      A.B.w628717 q S T ∧
    A.w389865 q n S + A.w389865 q n T + A.B.w628717 q S T ≤ A.w389865 q n (S ⊔ T) + A.w389865 q n (S ⊓ T) + 4

def w367644 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.v132842 q).w907786 n = 0 →
      A.w152852 y →
    w904492.w327685 y R → 0 < L → A.v011500 (R + L) (A.D y) (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ∧
    w225675 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).w219048 ≤ w225675 y.w219048 ∧
    (∀ P, A.w420401 P (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) =
        w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (A.w420401 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.w781854 q n (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) - A.w781854 q n y ≤ L * A.w389865 q n (y.step l)

def w474591 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (x Θ T : A.M.F), (A.v132842 q).b T ((A.v132842 q).v885041 x) + w530770 T.w219048 Θ.w219048 -
    w225675 T.w219048 * √(2 * A.B.w299765 q Θ x) ≤ (A.v132842 q).b T ((A.v132842 q).v885041 (x ⊞₂ Θ))

def w111904 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.w152852 w → A.w152852 Θ →
      w904492.w327685 w R →
    w904492.w327685 Θ R → 0 < N →
    A.B.w299765 q (m • Θ) (m • w) ≤ m *
        (A.B.v345744 q ((N : ℝ≥0) • w) Θ + m * w225675 Θ.w219048 ^ 2 / (2 * N))

end w439130.w906888.v602443
