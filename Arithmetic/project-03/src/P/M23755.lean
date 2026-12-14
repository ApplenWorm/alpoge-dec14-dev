module
public import P.M51566

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

theorem w994563 : w938128 := by
  intro w307406 w354342 w795580 ι _ _ V
  obtain ⟨T, p₁, hT⟩ := w354342 ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := w795580 ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (w307406 ι V K f hf)
  obtain ⟨c, w744135, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := w744135 i
  omega

end w439130.w611278
