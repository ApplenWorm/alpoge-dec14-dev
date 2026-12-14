module
public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial

theorem w506864 : w507520 := by
  intro w824644 𝒞 p _ k _ x g w P hI hP hg w713276 hw
  by_contra! w579418
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    w824644 𝒞 k (fun l => (x l).coeff 0) (fun G hG => w146660 (hI G hG)) w579418
  rw [P.as_sum, map_sum] at w713276
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  rw [ev, aeval_monomial] at hsne
  have w107972 : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v w573381 h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero w573381 (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp w573381)]),
      mul_zero]
  have w696798 : ∀ v ∈ s.support, 𝒞.v668546 v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v w573381
    rcases w671845 v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (w579418 m) (w107972 _ w573381)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact w107972 _ w573381 (hpos y (Nat.pos_of_ne_zero h))
      simp [v545052, Cone.v668546, hy]
    · simp [w476218, Cone.v668546]
  have hw' : w = p * Finsupp.weight (fun v : v973332 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [smul_eq_mul, smul_eq_mul, w696798 v w573381, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end w439130.w611278.w451509
