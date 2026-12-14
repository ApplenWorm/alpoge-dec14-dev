import Mathlib

namespace w439130.w893729

open Module

structure w626514 (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] where
  B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ
  f : N
  H : N
  w618655 : N → Prop
  c : Submodule K W → N
  ch : Submodule K W → ℝ

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

noncomputable def v857391 (A A' : Submodule K W) : ℝ := (finrank K A' : ℝ) - finrank K A

structure w626514.v602443 (Z : w626514 K W N) : Prop where
  fin : Module.Finite K W
  symm : ∀ D D', Z.B D D' = Z.B D' D
  iso : Z.B Z.f Z.f = 0
  rat : ∀ D, ∃ q : ℚ, Z.B Z.f D = q
  w431114 : ∀ D, Z.B Z.f D = 0 → Z.B D D ≤ 0
  zero : Z.w618655 0
  add : ∀ D D', Z.w618655 D → Z.w618655 D' → Z.w618655 (D + D')
  smul : ∀ (q : ℚ) D, 0 ≤ q → Z.w618655 D → Z.w618655 (q • D)
  w301740 : ∀ D, Z.w618655 D → 0 ≤ Z.B Z.f D ∧ 0 ≤ Z.B Z.H D
  w455305 : 0 < Z.B Z.H Z.H ∧ 0 ≤ Z.B Z.f Z.H
  bot : Z.c ⊥ = 0 ∧ Z.ch ⊥ = 0
  step : ∀ A A', A ≤ A' → v857391 A A' = 1 → Z.ch A' - Z.ch A = Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  bound : ∃ C : ℝ, ∀ A, Z.B Z.f (Z.c A) ≤ C
  w758638 : ∀ A A', A ≤ A' → (∀ A'', A ≤ A'' → A'' ≤ A' →
    v857391 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ v857391 A A'' * Z.B Z.f (Z.c A' - Z.c A)) →
      v857391 A A' * (Z.ch A' - Z.ch A) ≤ Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  two : ∀ (Q : Submodule K W) X, finrank K Q = 2 → 0 < Z.B Z.f X → Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X →
    ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) ∧
      (Z.w618655 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q - X)) ∨
        Z.w618655 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q + X)))
  line : ∀ (l : Submodule K W) P, finrank K l = 1 → Z.w618655 (Z.c l - P) → 0 < Z.B Z.f P → Z.B P P ≤ 0
  pos : ∀ A, Z.B Z.H (Z.c A) ≤ Z.B Z.H (Z.c ⊤)

def w803167 : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : w626514 K W N), Z.v602443 → 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2

end w439130.w893729
