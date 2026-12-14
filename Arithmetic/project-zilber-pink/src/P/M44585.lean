module

public import P.M53332
public import P.M10674
import P.M68411

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]

theorem v257266 : v767560 (w560912 L) := w927665.v257266

instance : v767560 (w560912 L) := v257266

theorem w955736 (x : w560912 L) : v563462 1 x = x := w927665.w955736 x

theorem w374550 (s t : ℝ≥0) (x : w560912 L) : v563462 (s * t) x = v563462 s (v563462 t x) :=
  w927665.w374550 s t x

theorem w276333 (x : w560912 L) : v563462 0 x = const 0 := w927665.w276333 x

theorem w352072 (t : ℝ≥0) (x y : w560912 L) : dist (v563462 t x) (v563462 t y) = t * dist x y :=
  w927665.w352072 t x y

theorem w731190 (s t : ℝ≥0) (x : w560912 L) :
    dist (v563462 s x) (v563462 t x) = |(s:ℝ) - t| * dist x (const 0) :=
  w927665.w731190 s t x

instance : w903466 (w560912 L) where
  zero := const 0
  smul := v563462
  one_smul := w955736
  mul_smul := w374550
  zero_smul' := w276333
  w889043 := w352072
  w373261 := w731190

theorem v974325 : (0 : w560912 L) = const 0 := rfl

theorem v050755 (t : ℝ≥0) (x : w560912 L) : t • x = v563462 t x := rfl

theorem w767154 (a : ℝ) : (0 : w560912 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem w927538 {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (a : ℝ) : (t • x).step a = x.step (a / t) :=
  w803702 ht x a

open w903466
def w880964 (x x' : w560912 L) : Prop := x ⊞₂ x' = 0
def w911999 (x x' : w560912 L) (S : L) : Prop := w530770 (v777704 S) x + w530770 (v777704 S) x' = 0
def w746031 (x x' z : w560912 L) : Prop := ∀ a, w911999 x x' (z.step a)
structure w469112 {J : Type} (x x' : J → w560912 L) : Prop where
  w224517 : ∀ j, w880964 (x j) (x' j)
  w990904 : ∀ i j, w746031 (x i) (x' i) (x j) ∧ w746031 (x i) (x' i) (x' j)
end w560912

end w357961
