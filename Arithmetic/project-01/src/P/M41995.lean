import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w458571

theorem w748444 : w189373 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.v534788 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, w234910 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, w068427, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact w100237 hc (w400189 K) (h.nil β i) _

end w439130.w906888.w731238.w853034
