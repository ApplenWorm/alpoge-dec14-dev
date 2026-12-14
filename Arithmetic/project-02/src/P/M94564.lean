import P.M83051
import P.M32220

namespace w439130.w902588

theorem w210888 : w475472 := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 w846707 w049594 hu w573381 hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu w573381 ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 w846707
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases w049594 P with h | h
    · have w961853 : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.w620740 hM (neg_ne_zero.mpr w961853) hs0, P.v755959 hM]
      have := (w573381 P).resolve_left w961853
      omega
    · rw [P.w620740 hM hu0 w846707]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end w439130.w902588
