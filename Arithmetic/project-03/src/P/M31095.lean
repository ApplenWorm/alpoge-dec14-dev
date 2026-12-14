module
public import P.M11396

public section

namespace w439130.w611278.w141474

open w439130.v587466 Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem w620597 (π : w689945 F B) (E : Fin g → F.w400530) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.w526046 (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.w414413, π.w382116.w171474,
    π.w294797, π.w877620]

theorem w571105 : w110070 := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.w526046 (E i) j) =
        (2 ^ F.w719261 : K) • of fun i j => F.w526046 (E i) j := by
      ext i j
      simp [F.w186220]
    rw [w620597 π, map_mul, RingHom.map_det, F.w179812, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.w382116.w701315, π.deriv_eq, π.w294797, π.w877620]
    have h : F.scale.mapMatrix ((of fun i j => F.w526046 (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.w719261) *
          ((of fun i j => F.w526046 (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.w186220, F.w804455]
    rw [map_mul, RingHom.map_det, F.w179812, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end w439130.w611278.w141474
