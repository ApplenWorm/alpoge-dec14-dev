module
public import P.M83014
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace w387988

open scoped WithZero

def w563940 {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def w829429 {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (w563940 A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def w235039 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (w563940 A B).toAffine.Point,
      ¬ w829429 v P → ¬ w829429 v Q → ¬ w829429 v (P - Q)

def w090271 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (w563940 A B).toAffine.Point, ¬ w829429 v ((n + 2).factorial • P)

def w529845 : Prop := w235039 → w090271

def w144861 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (w563940 A B).toAffine.Point, ¬ w829429 v ((12 : ℕ) • P)

def w604242 : Prop := w235039 → w144861

def w709532 : Prop :=
  w235039 → w090271 → w144861 →
    w524345 ∧ w459879 ∧ w050703

end w387988
