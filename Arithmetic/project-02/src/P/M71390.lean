import P.M41348

noncomputable section

namespace w439130.w893729.Inter

open scoped Matrix

theorem w316371 : w289284 := by
  intro L ι _ _ _ Z w512847
  classical
  let p : (ι → L) → MvPolynomial ι L := fun z => ∑ i, MvPolynomial.C (z i) * MvPolynomial.X i
  have hp : ∀ z l, MvPolynomial.eval l (p z) = l ⬝ᵥ z := by
    intro z l
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hp0 : ∀ z ∈ Z, p z ≠ 0 := by
    intro z hz h0
    apply w512847
    have w333658 : z = 0 := by
      funext i
      have h1 := hp z (Pi.single i 1)
      simp only [h0, map_zero] at h1
      simpa using h1.symm
    rwa [w333658] at hz
  by_contra hno
  have w728137 : ∏ z ∈ Z, p z = 0 := by
    apply MvPolynomial.funext
    intro l
    obtain ⟨z, hz, e⟩ : ∃ z ∈ Z, l ⬝ᵥ z = 0 := by
      by_contra hc
      exact hno ⟨l, fun z hz e => hc ⟨z, hz, e⟩⟩
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero hz (by rw [hp]; exact e)
  obtain ⟨z, hz, e⟩ := Finset.prod_eq_zero_iff.1 w728137
  exact hp0 z hz e

end w439130.w893729.Inter
