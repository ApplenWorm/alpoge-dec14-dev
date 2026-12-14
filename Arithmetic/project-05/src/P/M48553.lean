module
public import P.M00949

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

namespace w252112

theorem w316492 (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have w795580 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, w795580]

theorem w118033 (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := w316492 f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end w252112

open w252112 in
theorem w797368 : w252112 := by
  intro f hsep w795580
  refine ⟨w118033 f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end w439130.w859866.w451509
