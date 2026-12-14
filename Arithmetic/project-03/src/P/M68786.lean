module
public import P.M50044

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

theorem w268359 : w690174 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w990337, w029893, map_pow, zsmul_eq_mul, mul_comm]

end w439130.v447140.v804606
