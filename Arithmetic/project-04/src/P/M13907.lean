import Mathlib
import P.M28223
import P.M62824
import P.M81519
import P.M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def w950737 : Prop :=
  ∀ (w131897 w742685 : Type) [Field w131897] [Field w742685] [CharZero w131897] [DecidableEq w131897] [DecidableEq w742685]
    (φ : w131897 →+* w742685) (l : w131897),
    ∃ m : (w651222 l).toAffine.Point →+ (w651222 (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : w131897) (h : (w651222 l).toAffine.Nonsingular x y),
        ∃ h' : (w651222 (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def w750226 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def w405579 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : w300491 W, fr.v749107 (P + Q) = fr.v749107 P + fr.v749107 Q) ∧ Function.Bijective fr.v749107

def w125465 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : w300491 W,
      w972207 (fr.v749107 (w670872 W σ P)) = σ (w972207 (fr.v749107 P)) ∧
        F.w281531 (fr.v749107 (w670872 W σ P)) = σ fr.s / fr.s * σ (F.w281531 (fr.v749107 P))

def w625369 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (w651222 fr.lam).c₄ ^ 3 / (w651222 fr.lam).Δ

def w115846 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ S T : (w651222 l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      w972207 (S + T) * w972207 (S - T) * (w972207 S - w972207 T) ^ 2 = (w972207 S * w972207 T - l) ^ 2 ∧
        (w972207 (S + T) + w972207 (S - T)) * (w972207 S - w972207 T) ^ 2 =
          2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T

def w928075 : Prop :=
  ∀ (w131897 : Type) [Field w131897] (l w394176 w124289 : w131897),
    2 * (w394176 + w124289) * (w394176 * w124289 + l) + 4 * v150566 l * w394176 * w124289 =
      2 * w124289 * (w394176 - w124289) ^ 2 + 2 * (derivative (f l)).eval w124289 * (w394176 - w124289) + 4 * (f l).eval w124289

def w355796 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ T : (w651222 l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (w972207 T) ≠ 0 ∧ w972207 (2 • T) = (w972207 T ^ 2 - l) ^ 2 / (4 * (f l).eval (w972207 T))

def w766405 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (w651222 l).toAffine.Point, T ≠ 0 → T ≠ v994369 l hl → w972207 (T + v994369 l hl) = l / w972207 T

def w345413 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ S T : (w651222 l).toAffine.Point, S ≠ 0 → T ≠ 0 → w972207 S * w972207 T ≠ l →
      (S + T ≠ 0 → w972207 (S + T) ≠ 0) ∧ (S - T ≠ 0 → w972207 (S - T) ≠ 0) ∧
        Polynomial.C ((w972207 S * w972207 T - l) ^ 2) * (X - Polynomial.C (w972207 (S + T))⁻¹) *
            (X - Polynomial.C (w972207 (S - T))⁻¹) =
          Polynomial.C ((w972207 S * w972207 T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T) * X +
            Polynomial.C ((w972207 S - w972207 T) ^ 2)

def w559187 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation w131897 Γ₀) (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (T : (w651222 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (w972207 T) * v (n : w131897) ^ 2 ≤ max 1 (v l)

def w890476 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (w651222 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖w972207 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def w758603 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (O : ValuationSubring w131897) (l : w131897)
    (n : ℕ), 0 < n → O.valuation (2 * (n : w131897)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (w651222 l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (w972207 T) ≤ 1 ∧ O.valuation (V.w281531 T) ≤ 1

def w988018 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (O : ValuationSubring w131897) (l : w131897)
    (n : ℕ), 0 < n → O.valuation (2 * (n : w131897)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (w651222 l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.w281531 T) = 1

def w722323 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (O : ValuationSubring w131897) (l : w131897)
    (n : ℕ), 0 < n → O.valuation (2 * (n : w131897)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (w651222 l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (w972207 S - w972207 T) = 1

def w998768 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (w : AddValuation w131897 (WithTop ℤ))
    (l : w131897) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (K0 : Subfield w131897) (e wl : ℕ),
      w (2 * (v121985 l C : w131897)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (w962158 l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (w651222 l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (w972207 T) = 0)) ∧ v994369 l hl ∉ C0 ∧
            v121985 l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def w218839 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C], v994369 l hl ∉ C →
      V.w868153 l C = (v121985 l C : w131897) * l +
        ∑ᶠ T ∈ w571884 l C, (2 * v150566 l * w972207 (T + v994369 l hl) + 3 * w972207 (T + v994369 l hl) ^ 2)

def w395851 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C], v994369 l hl ∉ C →
      ∀ K0 : Subfield w131897, l ∈ K0 → (∀ i : ℕ, (w962158 l C).coeff i ∈ K0) → V.w868153 l C ∈ K0

def w489925 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (w : AddValuation w131897 (WithTop ℤ))
    (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      (∀ T ∈ w571884 l C, w (w972207 T) = 0) → w (V.w868153 l C) = v121985 l C • w l

end

end w733392.C
