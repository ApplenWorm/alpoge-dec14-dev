import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open scoped NNReal Classical

namespace w899683

theorem w932788 {k ι J : Type} [Field k] [Fintype ι] [DecidableEq ι] [Fintype J]
    (A : Matrix ι J k) (B : Matrix J ι k) :
    (A * B).det = ∑ r : ι → J, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  have w908846 : (A * B) = fun i => ∑ j, A i j • B j := by
    ext i l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.det, w908846]
  rw [show (Matrix.detRowAlternating (fun i => ∑ j, A i j • B j) : k) =
      (Matrix.detRowAlternating : (ι → k) [⋀^ι]→ₗ[k] k).toMultilinearMap
        (fun i => ∑ j, A i j • B j) from rfl, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

end w899683

theorem w492314 : w899683 := by
  intro k ι J _ _ _ _ β A B hA w557112
  rw [w899683.w932788] at w557112 ⊢
  have w713276 : (Finset.univ : Finset (ι → J)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact w557112 (by rw [h, Finset.sum_empty])
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ
    (fun r : ι → J => β (B.submatrix r id).det) w713276
  have hle : β (∑ r : ι → J, (∏ i, A i (r i)) * (B.submatrix r id).det) ≤
      β (B.submatrix r id).det := by
    refine β.map_sum_le fun s _ => ?_
    rw [map_mul]
    calc β (∏ i, A i (s i)) * β (B.submatrix s id).det ≤ 1 * β (B.submatrix s id).det := by
          gcongr
          rw [map_prod]
          exact Finset.prod_le_one fun i _ => hA i (s i)
      _ ≤ β (B.submatrix r id).det := by rw [one_mul]; exact hr s (Finset.mem_univ s)
  refine ⟨r, ?_, hle⟩
  by_contra hinj
  have h0 : (B.submatrix r id).det = 0 :=
    Matrix.detRowAlternating.map_eq_zero_of_not_injective (fun i => B (r i))
      fun h => hinj fun a b hab => h (by simp [hab])
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at hle
  exact w557112 hle

end w439130.w893729.Loc
