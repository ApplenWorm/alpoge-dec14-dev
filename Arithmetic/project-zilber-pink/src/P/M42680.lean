module

public import P.M99512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w771171
open w903466 v767560

variable {K : Type} [Field K] {M N : w322504.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : w696799 Γ M} {b : w696799 Γ N} (i : w024512 a b)
theorem w616392 : Isometry i.w392085 := w673103 _ _
theorem w685404 (x y : M.F) : dist (i.w392085 x) (i.w392085 y) = dist x y := (w616392 i).dist_eq x y
theorem w177984 (x y : M.F) : w530770 (i.w392085 x) (i.w392085 y) = w530770 x y := w314965 _ _ x y
theorem w178357 (x : M.F) : w225675 (i.w392085 x) = w225675 x := w438667 _ _ x
theorem w151272 (x y : M.F) : i.w392085 (x ⊞₂ y) = i.w392085 x ⊞₂ i.w392085 y := w127528 _ _ x y
theorem w145791 (t : ℝ≥0) (x : M.F) : i.w392085 (t • x) = t • i.w392085 x := w919229 _ _ t x
theorem w509197 (x : M.F) : (i.w392085 x).v463997 = x.v463997 := w028751 _ _ x
theorem w357399 (A : ℝ≥0) (x : M.F) : i.w392085 (x.v311397 A) = (i.w392085 x).v311397 A := w612431 _ _ A x
theorem w648786 {x y z : M.F} : w560912.w746031 (i.w392085 x) (i.w392085 y) (i.w392085 z) ↔ w560912.w746031 x y z :=
  w391645 _ _
theorem w238948 (A : ℝ≥0) (x : M.F) : dist (i.w392085 x) ((i.w392085 x).v311397 A) = dist x (x.v311397 A) := by
  rw [← w357399, w685404]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
theorem w343754 (i : w024512 a b) (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => i.w392085 (z s)) = w980156 z :=
  w001709 _ _ z
theorem w357956 (i : w024512 a b) (X : v287062 a) : (X.w386463 i).w725965 = i.w392085 X.w725965 := by
  simp [v287062.w725965, w590955, w024512.w392085, w761758]
theorem w592845 (i : w024512 a b) (X : v287062 a) : (X.w386463 i).v384309 = X.v384309 := by
  simp [v287062.v384309, w357956, w178357]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w064033 (i : w024512 a b) (X : v287062 a) : (X.w386463 i).V' = i.w392085 X.V' :=
  (w151272 i _ _).symm
end w357961.w080701.w771171
