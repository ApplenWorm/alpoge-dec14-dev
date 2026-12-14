module
public import P.M04309

@[expose] public section

namespace w439130.v447140
open MvPolynomial

theorem w659449 : w966790 := by
  intro d F x y l k hF hxy _hl hy w993891
  have key : y ∣ w206100 F x y - x ^ d * w206100 F 1 0 := by
    unfold w206100
    rw [eval_eq', eval_eq', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hd : s 0 + s 1 = d := by
      have h := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at h
      simpa using h
    rcases Nat.eq_zero_or_pos (s 1) with h1 | h1
    · have h0 : d = s 0 := by omega
      rw [h1, h0]
      simp only [pow_zero]
      exact ⟨0, by ring⟩
    · obtain ⟨j, hj⟩ : ∃ j, s 1 = j + 1 := ⟨s 1 - 1, by omega⟩
      rw [hj]
      exact ⟨F.coeff s * x ^ s 0 * y ^ j, by ring⟩
  have hc : IsCoprime ((l : ℤ) ^ k) (x ^ d) := (hxy.of_isCoprime_of_dvd_right hy).symm.pow_right
  have h3 := dvd_sub w993891 (hy.trans key)
  rw [sub_sub_cancel] at h3
  exact hc.dvd_of_dvd_mul_left h3

end w439130.v447140
