import P.M96061

namespace w439130.w733592.w419072

open w439130.V.w052580

theorem w435171 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K}
    (Δ : w546665 Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.w148481 O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, w573381, -⟩ := hz
  rw [w573381, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have w795580 : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← w795580, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end w439130.w733592.w419072
