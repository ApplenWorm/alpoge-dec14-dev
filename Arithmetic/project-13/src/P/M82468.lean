import P.M52416
import P.M55885
import P.M94539

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892
open w357961 w357961.w075803 w903466

variable {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ]

structure w194980 (Z : σ → v936915) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → w354531
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, w932892 (w060389 (g v) Z) (w519805 Z α γ 1 (N v)) π'
  E : v746865.w494126 A k
  w858857 : ∀ v, E.w858857 v = w353126.v272779 (N v)
  w501155 : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  w634693 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace w194980
variable {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : w194980 Z α γ y ρ k N H π')
def v892529 (s : ℤ × ℤ) : A.M.F := F.E.v892529 (v385319 s)
def v364617 (_F : w194980 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def v764731 (_F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end w194980
end w439130.E.v902892
