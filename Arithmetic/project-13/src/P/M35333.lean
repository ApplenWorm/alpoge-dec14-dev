import P.M60383

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w589591 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.w955899 q a U U' ∧ A.B.w955899 q a U U' ≤ w370835 a * w919496.rel U U'

def w970708 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' w070701 : A.M.Sub Unit), a ≠ 0 →
    A.B.w955899 q a U w070701 ≤ A.B.w955899 q a U U' + A.B.w955899 q a U' w070701

def w994861 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' V : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    A.B.w955899 q a (U ⊔ U') V ≤ A.B.w955899 q a U V + A.B.w955899 q a U' V + A.B.w628717 q U U' ∧
    A.B.w955899 q a V (U ⊓ U') ≤ A.B.w955899 q a V U + A.B.w955899 q a V U' + A.B.w628717 q U U' ∧
    w691912 q a * w919496.rel U U' - A.B.w955899 q a U U' ≤ A.B.w628717 q U U'

end w439130.w906888.v602443

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w935062 : Prop :=
  ∀ (A : v166225) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.w152852 (z v) ∧ w904492.w327685 (z v) R) → Nonempty (A.w569116 k R H N z)

def w582614 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (s : A.v129527),
      (∀ v, s ≠ N v) →
    A.v011500 (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * w168457 s + 2 * (k * R) * w848556 A.F +
      w993491 2000 k R H) (C.v892529 s)

def w826909 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z),
    ∃ (f : A.w682678 → ℝ) (g : Nat.Primes → ℝ), A.w098372 f g ∧
    w212787 g (2 * (k * R) * (∑ v, A.D (z v) + w993491 2000 k R H)) ∧ ∀ (P : A.w682678) (s : A.v129527),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : v608917 P.1))) → dist (A.w420401 P (C.v892529 s))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v))
                 (w356867 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def w261128 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.v892529 u) ≤ ∑ v, A.D (z v) +
      Real.log u * (w225675 (C.v892529 u).w219048 * (∑ v, w225675 (z v).w219048 - w225675 (C.v892529 u).w219048)) +
          (k + 1) * w023137 2000 k R H

def w306211 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    w212787 g (∑ v, A.D (z v) + w993491 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.v132842 q).v885041 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.v892529 0))
        ((A.v132842 q).v885041 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.v892529 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def w036099 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z)
      (q : Nat.Primes) (s u : A.v129527)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.w955899 q (u ^ G) ((C.v892529 0).step a) ((C.v892529 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.v892529 0) + w993491 2000 k R H

end w439130.w906888.v602443

end

end
