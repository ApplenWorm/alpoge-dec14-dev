module

public import P.M90368
public import P.M81457
public import P.M18613

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime]
theorem w206656 (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def w231339 {n n' : M.F} (h : w560912.w880964 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : w904492.v174840 M :=
  (w957648 h (w206656 p j) θ (ϱ * p ^ j)).choose
def w189907 (e : w904492.v174840 M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure w352155 (e c : w904492.v174840 M) (cs : ℤ → w904492.v174840 M) : Prop where
  w990904 : w560912.w746031 e.z e.z' c.z ∧ w560912.w746031 e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ w189907 e m = (cs m).z.step t ⊓ w189907 e m ∧
    c.z'.step t ⊓ w189907 e m = (cs m).z'.step t ⊓ w189907 e m
structure w924358 (α α' β β' : M.F) : Prop where
  w542027 : w560912.w880964 α α'
  w373843 : w560912.w880964 β β'
  w990904 : w560912.w746031 α α' β ∧ w560912.w746031 α α' β'

end w357961.w080701
