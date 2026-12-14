import P.M33622
import P.M04601
import P.M05561

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix

theorem w599590 : w738652 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.w858857
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (w559729.w433939 a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((w559729.w860305 a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _

end w581521.w380013.w256058
