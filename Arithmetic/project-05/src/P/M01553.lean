module
public import P.M04432
public import P.M59593
public import P.M37832
public import P.M90039
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w540967 (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(w341782 f k X : ℝ) - w651094 f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - w042680 f.natDegree (A f.natDegree) / 2)

def w313165 (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def w825112 (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  w776259 w812922 w839403 r H k (w313165 T r)

def w092470 : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => w839403 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def w513201 : Prop := Computable fun x : ℕ × ℕ × ℕ => w812922 x.1 x.2.1 x.2.2

def w592498 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => w825112 T x.1 x.2.1 x.2.2

def w849099 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (w430385 T) ∧ Computable (w313165 T)

end w439130.w859866.w451509
