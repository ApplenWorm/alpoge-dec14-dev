import Mathlib
import P.M62824
import P.M13907
import P.M20746

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.C

open WeierstrassCurve.Affine w733392.C.w409227

theorem w082847 : w733392.C.w950737 := by
  intro w131897 w742685 _ _ _ _ _ φ l
  have hW : (w651222 l).toAffine.map φ = (w651222 (φ l)).toAffine := by
    ext <;> simp [w651222, v150566]
  have w131407 : ∀ x y : w131897, (w651222 l).toAffine.Nonsingular x y →
      (w651222 (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((w651222 l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : w131897, (fun _ y => φ y) x ((w651222 l).toAffine.negY x y) =
      (w651222 (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((w651222 l).toAffine.map_negY φ x y).symm
  have w784412 : ∀ x1 w838305 w223984 y2 : w131897, (w651222 l).toAffine.Equation x1 w223984 →
      (w651222 l).toAffine.Equation w838305 y2 → ¬(x1 = w838305 ∧ w223984 = (w651222 l).toAffine.negY w838305 y2) →
      (w651222 (φ l)).toAffine.slope (φ x1) (φ w838305) ((fun _ y => φ y) x1 w223984) ((fun _ y => φ y) w838305 y2) =
        φ ((w651222 l).toAffine.slope x1 w838305 w223984 y2) := by
    intro x1 w838305 w223984 y2 _ _ _
    rw [← hW]
    exact (w651222 l).toAffine.map_slope φ x1 w838305 w223984 y2
  have w577966 : ∀ x1 w838305 t : w131897, φ ((w651222 l).toAffine.addX x1 w838305 t) =
      (w651222 (φ l)).toAffine.addX (φ x1) (φ w838305) (φ t) := by
    intro x1 w838305 t
    rw [← hW]
    exact ((w651222 l).toAffine.map_addX φ x1 w838305 t).symm
  have w864349 : ∀ x1 w838305 w223984 t : w131897,
      (fun _ y => φ y) ((w651222 l).toAffine.addX x1 w838305 t) ((w651222 l).toAffine.addY x1 w838305 w223984 t) =
        (w651222 (φ l)).toAffine.addY (φ x1) (φ w838305) ((fun _ y => φ y) x1 w223984) (φ t) := by
    intro x1 w838305 w223984 t
    rw [← hW]
    exact ((w651222 l).toAffine.map_addY φ x1 w223984 w838305 t).symm
  have w425739 : ∀ x : w131897, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (w984794 φ (fun _ y => φ y) w131407)
      (w349629 φ (fun _ y => φ y) φ w131407 hneg φ.injective w425739 w784412 w577966 w864349),
    w075566 φ (fun _ y => φ y) w131407 φ.injective w425739, fun x y h => ⟨w131407 x y h, rfl⟩⟩

end w733392.C
