module

public import P.M44660
public import P.M35449
public import P.M65033
public import P.M41727
public import P.M44989
public import P.M89238
public import P.M47387
public import P.M78307
public import P.M95573
public import P.M78089
public import P.M69642
public import P.M18843
public import P.M50779
public import P.M75980

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496
open w357961.w075803.v232698 (v928440)

def w862484 (A : v746865) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ v928440 m, Real.log ℓ * w927660.w903618 ℓ (φ * m.factorization ℓ) U U'

theorem w756530 {R : w913560} (S : v232698 R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.w862484 m φ U U' = w862484 S.A m φ U U' := rfl

def w332695 (A : v746865) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U'

def w570545 {α : Type} : w689164 α → ℕ
  | .atom _ => 1
  | .sup x y => w570545 x + w570545 y
  | .inf x y => w570545 x + w570545 y

def w966652 {α : Type} (g : α → ℝ) : w689164 α → ℝ
  | .atom a => g a
  | .sup x y => w966652 g x + w966652 g y
  | .inf x y => w966652 g x + w966652 g y

def w193843 (A : v746865) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : w689164 α → ℝ
  | .atom _ => 0
  | .sup x y => w193843 A P f x + w193843 A P f y + A.w640768 P (x.eval f) (y.eval f)
  | .inf x y => w193843 A P f x + w193843 A P f y + A.w640768 P (x.eval f) (y.eval f)

def w926895 : Prop := ∀ (A : v746865) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ w862484 A m φ U U' ∧ w862484 A m φ U U' ≤ Real.log m * φ * rel U U'

def v297605 : Prop := ∀ (A : v746865) (m : ℕ) (φ : ℝ) (U U' w070701 : A.M.Sub Unit), 0 ≤ φ →
  w862484 A m φ U w070701 ≤ w862484 A m φ U U' + w862484 A m φ U' w070701

def w209888 : Prop := ∀ (A : v746865) (d : v622112 A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.v968609 U → A.v968609 U' →
  w862484 A m φ (U ⊔ U') V ≤ w862484 A m φ U V + w862484 A m φ U' V + w332695 A U U' ∧
  w862484 A m φ V (U ⊓ U') ≤ w862484 A m φ V U + w862484 A m φ V U' + w332695 A U U'

def w107795 : Prop := ∀ (A : v746865) (d : v622112 A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.v968609 U → A.v968609 U' →
  Real.log m * φ * rel U U' - w862484 A m φ U U' ≤ w332695 A U U'

def w608183 : Prop := ∀ (A : v746865) (d : v622112 A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.v968609 U → A.v968609 U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - w862484 A (m f) (φ f) U U') ≤ w332695 A U U'

def w774279 : Prop := ∀ (A : v746865) (d : v622112 A) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
  0 ≤ w332695 A U U' ∧ w332695 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def w352017 : Prop := ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : w689164 α),
  x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) → A.v968609 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ w570545 x * (D + 4)

def w167885 : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def w604465 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def w588463 : Prop := ∀ (A : v746865) (d : v622112 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
  v560712 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.w640768 P U U' ∧
  v560712 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.w640768 P U U'

def w678882 : Prop := ∀ (A : v746865) (d : v622112 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : w689164 α), x.v783589 (fun a => A.v968609 (f a)) →
  v560712 (A.red P (x.eval f)) (x.eval V) ≤ w966652 (fun a => v560712 (A.red P (f a)) (V a)) x + w193843 A P f x

def v773960 : Prop := ∀ (A : v746865) (d : v622112 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : w689164 α),
  x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ w570545 x * (4 + w570545 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → w193843 A P f x ≤ w570545 x * η

end w439130.E.w175802
