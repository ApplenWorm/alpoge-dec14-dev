module

public import P.M73293

@[expose] public section

namespace w387988

open Polynomial

theorem w436658 : w869342 := by
  intro f hf
  set g := f.map (Int.castRingHom ℚ) with w697879
  have hg : g.Monic := hf.map _
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf h0
    have h1 : (1 : ℤ[X]).discr = 1 := by simpa using discr_C (1 : ℤ)
    simp [g, h1]
  have w795580 : g.natDegree = f.natDegree := hf.natDegree_map _
  have hres : resultant g (derivative g) =
      resultant g (derivative g) f.natDegree (f.natDegree - 1) := by
    rw [natDegree_derivative, w795580]
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hg, isUnit_iff_ne_zero, hres, w697879,
    derivative_map, resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos),
    hf.leadingCoeff]
  simp

end w387988
