import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma w391589 (Hp : p → p → MvPolynomial (w768082 g × w768082 g) ℝ) (J : v460876 g ℝ) :
    w061024 (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => w061024 Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [w061024, blockDiagonal_apply]
  · simp [w061024, blockDiagonal_apply, h]

private lemma w503618 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    w069117 ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => w069117 ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [w069117, blockDiagonal_apply]
  · simp [w069117, blockDiagonal_apply, h]

private lemma w700436 (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem w025288 : w018692 := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            w832235 := { toFun := fun a => blockDiagonal fun _ : q => R.w832235 a
                         map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                         map_smul' := fun c a => by
                           simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.w832235 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, w107538 := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v w573381
    rw [w391589, w700436]
    exact (R.pos v w573381).kronecker PosDef.one
  · intro γ v w573381
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [w391589, w391589, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v w573381]
  · intro v w573381 w
    simp only [w391589, LinearMap.coe_mk, AddHom.coe_mk]
    rw [w503618, ← blockDiagonal_mul, R.w107538 v w573381 w]

end w810138.w468798
