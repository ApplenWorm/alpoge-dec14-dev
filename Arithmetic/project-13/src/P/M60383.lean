import P.M50986
import P.M38895
import P.M39727
import P.M55885

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

namespace v166225
variable (A : v166225)
def v011500 (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.w152852 y ∧ w904492.w327685 y R ∧ A.D y ≤ D
def w098372 (f : A.w682678 → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.v129527 →+* v608917 P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure w569116 (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.w494126 k
  w858857 : ∀ v, E.w858857 v = w353126.v272779 (N v)
  w501155 : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  w634693 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def w569116.v892529 {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (s : A.v129527) :
    A.M.F :=
  C.E.v892529 ((s : A.F), 1)
end v166225

def w212787 (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def w993491 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : v166225) (c : ℝ)
structure w363419 : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    w212787 (fun ℓ => A.B.v345744 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.w098372 (fun P => dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.v345744 ℓ y z) ∧
    A.w098372 (fun P => w530770 (A.w420401 P y) (A.w420401 P z) - w530770 y z) (fun ℓ => 4 * R * A.B.v345744 ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.v968609 U → A.v968609 U' →
    w212787 (fun ℓ => A.B.w640768 ℓ U U') (4 - A.v957260 U - A.v957260 U') ∧
    A.v957260 U + A.v957260 U' - 4 ≤ A.v957260 (U ⊔ U') ∧ A.v957260 U + A.v957260 U' - 4 ≤ A.v957260 (U ⊓ U') ∧
    A.w098372 (fun P => w919496.v560712 (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U'))
        (fun ℓ => A.B.w640768 ℓ U U') ∧
    A.w098372 (fun P => w919496.v560712 (A.v040221 P (U ⊓ U')) (A.v040221 P U ⊓ A.v040221 P U'))
        (fun ℓ => A.B.w640768 ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.w152852 y → w904492.w327685 y R → -A.v957260 (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.w152852 y → w904492.w327685 y R → A.v011500 R (A.d₀.D y) (A.B.w236950 y)

structure w261602 : Prop where
  inv : ∀ (q : Nat.Primes) (g : w354531) (n : A.X q),
      (∀ T, A.v968609 T → A.w389865 q (g • n) (A.w362792 g T) = A.w389865 q n T) ∧
    ∀ y, A.w152852 y → A.w781854 q (g • n) (g • y) = A.w781854 q n y
  w994276 : ∀ (q : Nat.Primes) (n n' : A.X q), (A.v132842 q).w907786 n = 0 → (A.v132842 q).w907786 n' = 0 →
    (∀ T, |A.w389865 q n T - A.w389865 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.w781854 q n y - A.w781854 q n' y| ≤ Real.log q * (w225675 y.w219048 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.w689796 q S n - A.B.w689796 q T n| ≤ √(w919496.v560712 S T) * dist n v887503.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.v132842 q).w907786 n = 0 →
    A.w781854 q n (x • w560912.v777704 T) = -(x * A.w389865 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.v132842 q).w907786 n = 0 → 1 ≤ R →
      A.w152852 y → A.w152852 z →
    w904492.w327685 y R → w904492.w327685 z R → A.w781854 q n (y ⊞₂ z) ≤
        A.w781854 q n y + A.w781854 q n z + c * R * Real.log (2 * R)
  w853319 : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.v968609 S → A.v968609 T → 0 ≤
      A.B.w628717 q S T ∧
    A.w389865 q n S + A.w389865 q n T + A.B.w628717 q S T ≤ A.w389865 q n (S ⊔ T) + A.w389865 q n (S ⊓ T) + 4
  w599225 : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.v132842 q).w907786 n = 0 →
      A.w152852 y → w904492.w327685 y R →
    0 < L → A.v011500 (R + L) (A.D y) (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ∧
    w225675 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).w219048 ≤ w225675 y.w219048 ∧
    (∀ P, A.w420401 P (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) =
        w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (A.w420401 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.w781854 q n (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) - A.w781854 q n y ≤ L * A.w389865 q n (y.step l)
  w617739 : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.v132842 q).b T ((A.v132842 q).v885041 x) + w530770 T.w219048 Θ.w219048 -
    w225675 T.w219048 * √(2 * A.B.w299765 q Θ x) ≤ (A.v132842 q).b T ((A.v132842 q).v885041 (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.w152852 w → A.w152852 Θ →
      w904492.w327685 w R → w904492.w327685 Θ R →
    0 < N → A.B.w299765 q (m • Θ) (m • w) ≤
        m * (A.B.v345744 q ((N : ℝ≥0) • w) Θ + m * w225675 Θ.w219048 ^ 2 / (2 * N))

structure w877795 : Prop where
  le : ∀ (q : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.w955899 q a U U' ∧ A.B.w955899 q a U U' ≤ w370835 a * w919496.rel U U'
  w881442 : ∀ (q : Nat.Primes) (a : A.v129527) (U U' w070701 : A.M.Sub Unit), a ≠ 0 →
    A.B.w955899 q a U w070701 ≤ A.B.w955899 q a U U' + A.B.w955899 q a U' w070701
  index : ∀ (q : Nat.Primes) (a : A.v129527) (U U' V : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    A.B.w955899 q a (U ⊔ U') V ≤ A.B.w955899 q a U V + A.B.w955899 q a U' V + A.B.w628717 q U U' ∧
    A.B.w955899 q a V (U ⊓ U') ≤ A.B.w955899 q a V U + A.B.w955899 q a V U' + A.B.w628717 q U U' ∧
    w691912 q a * w919496.rel U U' - A.B.w955899 q a U U' ≤ A.B.w628717 q U U'

structure w325526 : Prop where
  w701285 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.w152852 (z v) ∧ w904492.w327685 (z v) R) → Nonempty (A.w569116 k R H N z)
  height : ∀ {k R H N z} (C : A.w569116 k R H N z) (s : A.v129527), (∀ v, s ≠ N v) → A.v011500 (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * w168457 s + 2 *
        (k * R) * w848556 A.F + w993491 c k R H) (C.v892529 s)
  red : ∀ {k R H N z} (C : A.w569116 k R H N z), ∃ (f : A.w682678 → ℝ) (g : Nat.Primes → ℝ), A.w098372 f g ∧
    w212787 g (2 * (k * R) * (∑ v, A.D (z v) + w993491 c k R H)) ∧ ∀ (P : A.w682678) (s : A.v129527),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : v608917 P.1))) → dist (A.w420401 P (C.v892529 s))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v))
                 (w356867 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  w464261 : ∀ {k R H N z} (C : A.w569116 k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.v892529 u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (w225675 (C.v892529 u).w219048 * (∑ v, w225675 (z v).w219048 - w225675 (C.v892529 u).w219048)) +
        (k + 1) * w023137 c k R H
  step : ∀ {k R H N z} (C : A.w569116 k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    w212787 g (∑ v, A.D (z v) + w993491 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.v132842 q).v885041 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.v892529 0))
          ((A.v132842 q).v885041 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.v892529 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.w569116 k R H N z) (q : Nat.Primes) (s u : A.v129527) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.w955899 q (u ^ G) ((C.v892529 0).step a) ((C.v892529 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.v892529 0) + w993491 c k R H

structure v602443 : Prop where
  nonneg : 0 ≤ c
  box : w363419 A c
  twist : w261602 A c
  len : w877795 A
  w482450 : w325526 A c

def w333373 : Prop := ∀ A : v166225, v602443 A 2000

end w439130.w906888.w682013
