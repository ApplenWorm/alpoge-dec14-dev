module

public import P.M41576

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w080701
open w903466
variable {K : Type} [Field K] {M : w322504.{0} K} {Ξ x y z : M.F}

theorem w623087.v419109 (Ξ x : M.F) : w623087 Ξ x x :=
  le_antisymm ((w710531 Ξ x x).trans_eq (dist_self x)) (w794165 Ξ x x)
theorem w623087.symm (h : w623087 Ξ x y) : w623087 Ξ y x := (w226878 Ξ y x).trans h
theorem w623087.trans (h : w623087 Ξ x y) (h' : w623087 Ξ y z) : w623087 Ξ x z :=
  le_antisymm ((w436754 Ξ x y z).trans_eq (by rw [h, h', add_zero])) (w794165 Ξ x z)
theorem w623087.smul (h : w623087 Ξ x y) (c : ℝ≥0) : w623087 Ξ (c • x) (c • y) := by
  unfold w623087 at h ⊢
  rw [w550239, h, mul_zero]
theorem w012130 :
    w623087 Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ w299084 Ξ x y, fun h => tendsto_nhds_unique (w299084 Ξ x y) h⟩
theorem w623087.w271828 (h : w623087 Ξ x y) (z : M.F) : w831518 Ξ x z = w831518 Ξ y z := by
  have h₁ := w436754 Ξ x y z
  have h₂ := w436754 Ξ y x z
  have h₃ : w831518 Ξ y x = 0 := h.symm
  unfold w623087 at h
  linarith

end w357961.w080701
