import P.M01284
import P.M46478

namespace w595962

open w242173.K NumberField Height MvPolynomial Module

structure w867674 (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → w529675 (Fin g) N → L
  w499241 : w421579 Ω
  w799957 : ∀ j, v760179 i (y j) (v779970 N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (w529675 (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (v779970 N Ω (j • a)) Q = 0) →
    ∀ x, eval (v779970 N Ω x) Q = 0

def w867674.w914227 {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : w867674 g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def w129367 (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : w867674 g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.w914227 η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def v741303 (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : w867674 g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.w914227 η → 1 + logHeight (o.y 0) ≤ c * η

def w339496 : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * w493923 g ≤ N → 4 ∣ N →
  (w313156.w402570 → ∃ c, v741303 g N d c fun _ => True) ∧
    (w313156.v878938 → (∃ c, w129367 g N d c 1) ∧ ∀ D : ℕ, ∃ c, v741303 g N d c (·.natAbs ≤ D))

end w595962
