import P.M44660
import P.M35449
import P.M65033
import P.M41727
import P.M44989
import P.M89238
import P.M47387
import P.M78307
import P.M95573
import P.M78089
import P.M69642
import P.M18843
import P.M50779
import P.M75980

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w683092
open w357961 w357961.w075803 w357961.w560388 w903466 w919496
open w357961.w075803.v232698 (v928440)

def w996999 (A : v746865) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ v928440 m, Real.log ℓ * w927660.w903618 ℓ (φ * m.factorization ℓ) U U'

def w945147 (A : v746865) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U'

def w761861 {α : Type} : w689164 α → ℕ
  | .atom _ => 1
  | .sup x y => w761861 x + w761861 y
  | .inf x y => w761861 x + w761861 y

def w741490 {α : Type} (g : α → ℝ) : w689164 α → ℝ
  | .atom a => g a
  | .sup x y => w741490 g x + w741490 g y
  | .inf x y => w741490 g x + w741490 g y

def w180108 (A : v746865) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : w689164 α → ℝ
  | .atom _ => 0
  | .sup x y => w180108 A P f x + w180108 A P f y + A.w640768 P (x.eval f) (y.eval f)
  | .inf x y => w180108 A P f x + w180108 A P f y + A.w640768 P (x.eval f) (y.eval f)

def w546755 : Prop := ∀ (A : v746865) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ w996999 A m φ U U' ∧ w996999 A m φ U U' ≤ Real.log m * φ * rel U U'

def w293329 : Prop :=
  ∀ (A : v746865) (m : ℕ) (φ : ℝ) (U U' w070701 : A.M.Sub Unit), 0 ≤ φ →
    w996999 A m φ U w070701 ≤ w996999 A m φ U U' + w996999 A m φ U' w070701

def w078217 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    0 ≤ w945147 A U U' ∧ w945147 A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def w157953 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : w689164 α),
    x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) →
      A.v968609 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ w761861 x * (D + 4)

def w633901 : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def w035039 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def w747911 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : w689164 α),
    x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ w761861 x * (4 + w761861 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → w180108 A P f x ≤ w761861 x * η

def w953969 : Prop :=
  ∀ (A : v746865) (_ : v622112 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    v560712 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.w640768 P U U' ∧
    v560712 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.w640768 P U U'

def v988086 : Prop :=
  ∀ (A : v746865) (_ : v622112 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : w689164 α), x.v783589 (fun a => A.v968609 (f a)) →
    v560712 (A.red P (x.eval f)) (x.eval V) ≤
      w741490 (fun a => v560712 (A.red P (f a)) (V a)) x + w180108 A P f x

def w484570 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : w689164 α),
    x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ w761861 x * (4 + w761861 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        v560712 (A.red P (x.eval f)) (x.eval V) ≤
          w741490 (fun a => v560712 (A.red P (f a)) (V a)) x + w761861 x * η

def w681057 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |w228818 d b - w228818 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def w195894 : Prop := ∀ (L : Type) [w694147 L] (y : w560912 L) (v : ℝ≥0), 0 < v →
  y.v008408 = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = w228818 (Real.sqrt v) c

def w394401 : Prop :=
  ∀ (L : Type) [w694147 L] (x w : w560912 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.v008408 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    v560712 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def w666123 : Prop :=
  ∀ (A : v746865) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.v008408 = ProbabilityTheory.gaussianReal 0 v →
    dist (A.w420401 P y) w ≤ e →
    v560712 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def w516825 : Prop :=
  w546755 ∧ w293329 ∧ w078217 ∧ w157953 ∧
    w633901 ∧ w035039 ∧ w747911 ∧ w953969 ∧ v988086 ∧
    w484570 ∧ w681057 ∧ w195894 ∧ w394401 ∧
    w666123

end w403962.w683092
