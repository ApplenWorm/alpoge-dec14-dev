module
public import P.M22421

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem w500701 {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (e₁ e₂ : (Fin 2 → ZMod p) →+ G) (w264725 : ∀ T, p • T = 0 → T ∈ e₂.range) (v : Fin 2 → ZMod p) :
    ∃ w, e₂ w = e₁ v := by
  have w573381 : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (w264725 _ (by rw [← map_nsmul, w573381, map_zero]))

theorem w451294 {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (e₁ e₂ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (w264725 : ∀ T, p • T = 0 → T ∈ e₂.range) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod p), P.det ≠ 0 ∧ ∀ v, e₁ v = e₂ (P.mulVec v) := by
  classical
  choose g hg using w500701 p e₁ e₂ w264725
  let g' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := h₂ (by simp [hg])
      map_add' := fun v w => h₂ (by simp [hg]) }
  let L := g'.toZModLinearMap p
  have hL : ∀ v, LinearMap.toMatrix' L *ᵥ v = g v := fun v => LinearMap.toMatrix'_mulVec L v
  refine ⟨LinearMap.toMatrix' L, ?_, fun v => by rw [hL, hg]⟩
  have hinj : Function.Injective (LinearMap.toMatrix' L).mulVec := by
    intro v w hvw
    have hvw' : g v = g w := by rw [← hL, ← hL]; exact hvw
    apply h₁
    rw [← hg v, ← hg w, hvw']
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

end w387988.v622112
