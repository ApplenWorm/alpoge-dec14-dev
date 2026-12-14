import Mathlib
import P.M28223
import P.M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section w538504

variable {w131897 : Type*} [Field w131897] [DecidableEq w131897]

def w281531 {W : WeierstrassCurve.Affine w131897} : W.Point → w131897
  | .zero => 0
  | .some _ y _ => y

variable (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point)

def w248530 : RatFunc w131897 :=
  RatFunc.X + ∑ᶠ T ∈ w571884 l C,
    (algebraMap w131897 (RatFunc w131897) ((derivative (f l)).eval (w972207 T)) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) +
      2 * algebraMap w131897 (RatFunc w131897) ((f l).eval (w972207 T)) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2)

def w136728 : RatFunc w131897 :=
  (w248530 l C + algebraMap w131897 (RatFunc w131897) (v150566 l / 3)) / (v121985 l C : RatFunc w131897)

def w007963 (ξ : RatFunc w131897) : RatFunc w131897 :=
  2 * algebraMap w131897[X] (RatFunc w131897) (f l) * w053562 ξ -
    algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) * ξ

def w868153 : w131897 := l * ∏ᶠ T ∈ w571884 l C, l / w972207 T ^ 2

def w966916 : Fin 6 → w131897 := ![1, l, a l, P l C, Q l C, R l C]

abbrev w910061 (L : Type*) [Field L] [Algebra w131897 L] [DecidableEq L] :
    (w651222 l).toAffine.Point →+ ((w651222 l).toAffine⁄L).Point :=
  Point.baseChange (W' := (w651222 l).toAffine) w131897 L

end w538504

def w531274 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
    w136728 l C = RatFunc.X + algebraMap w131897 (RatFunc w131897) (p l C) - M l (w156585 l C)

def w388370 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra w131897 L] [DecidableEq L] (S : ((w651222 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ w910061 l L T) →
        RatFunc.eval (algebraMap w131897 L) (w972207 S) (w248530 l C) =
          w972207 S + ∑ᶠ T ∈ w571884 l C, (w972207 (S + w910061 l L T) - algebraMap w131897 L (w972207 T))

def w516528 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra w131897 L] [DecidableEq L] (S : ((w651222 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ w910061 l L T) →
        w281531 S * RatFunc.eval (algebraMap w131897 L) (w972207 S) (w053562 (w248530 l C)) =
          ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), w281531 (S + w910061 l L T)

def w130534 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra w131897 L] [DecidableEq L] (S : ((w651222 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ w910061 l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap w131897 L) (w972207 (S + w910061 l L U)) (w248530 l C) =
            RatFunc.eval (algebraMap w131897 L) (w972207 S) (w248530 l C) ∧
          w281531 (S + w910061 l L U) *
                   RatFunc.eval (algebraMap w131897 L) (w972207 (S + w910061 l L U)) (w053562 (w248530 l C)) =
            w281531 S * RatFunc.eval (algebraMap w131897 L) (w972207 S) (w053562 (w248530 l C))

def w628310 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      algebraMap w131897[X] (RatFunc w131897) (f l) * w053562 (w248530 l C) ^ 2 = aeval (w248530 l C) (g l C)

def w157720 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      algebraMap w131897[X] (RatFunc w131897) (f l) * w053562 (w136728 l C) ^ 2 =
        (v121985 l C : RatFunc w131897) * aeval (w136728 l C) (w552813 l C)

def w603518 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] (l : w131897) (ξ : RatFunc w131897),
    w007963 l ξ = algebraMap w131897[X] (RatFunc w131897) (f l) * M l (ξ / algebraMap w131897[X] (RatFunc w131897) (f l))

def w663787 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc w131897) (α β : w131897),
      M l z = algebraMap w131897 (RatFunc w131897) α + algebraMap w131897 (RatFunc w131897) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def w838468 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (δ : Derivation ℤ w131897 w131897), δ l = 1 →
      ∀ i : Fin 5, δ (w219778 l C i) = MvPolynomial.aeval (w219778 l C) (D ℤ (MvPolynomial.X i))

def w740591 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (w651222 l).toAffine.Point) [Finite C] [Finite C'],
      v121985 l C = v121985 l C' → w219778 l C = w219778 l C' → C = C'

def w248617 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (w219778 l C) (v601280 ℤ) ≠ 0

def w163084 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C], w767388 (w219778 l C)

def w468040 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      Height.logHeight (w966916 l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * v818239 l + 25 * Real.log (6 * (v121985 l C : ℝ))

def w474257 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C], v994369 l hl ∉ C →
      v818239 (w868153 l C) ≤ 2 * v818239 l + 20 * Real.log (2 * (v121985 l C : ℝ))

end

end w733392.V
