import P.M36082

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w733592.w214604

theorem w557218 {k : Type} [Field k] {M : ℕ} (P : MvPolynomial (Fin (M + 1)) k)
    {d : ℕ} (hd : P.totalDegree ≤ d) : ∃ H : MvPolynomial (Fin (M + 1)) k, H.IsHomogeneous d ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] (z : Fin (M + 1) → S), z 0 = 1 → aeval z H = aeval z P := by
  classical
  refine ⟨∑ s ∈ P.support, monomial s (P.coeff s) * X 0 ^ (d - s.degree), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hs' : s.degree ≤ d := (le_totalDegree hs).trans hd
    have h := (isHomogeneous_monomial (d := s) (P.coeff s) rfl).mul
      (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (d - s.degree))
    rwa [Nat.add_sub_cancel' hs'] at h
  · intro S _ _ z hz
    simp only [map_sum, map_mul, map_pow, aeval_X, hz, one_pow, mul_one]
    conv_rhs => rw [P.as_sum, map_sum]

theorem w660088 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)
    {F : Type} [Field F] [Algebra k F] {r : Fin (Y.M + 1) → F} (hr : w405265 Y r) (hr0 : r 0 = 1)
    {P : MvPolynomial (Fin (Y.M + 1)) k} (hP : aeval Y.x P = 0) : aeval r P = 0 := by
  obtain ⟨H, hH, w767865⟩ := w557218 P le_rfl
  rw [← w767865 F r hr0]
  exact hr.2 H _ hH (by rw [w767865 K Y.x Y.x_zero]; exact hP)

theorem w184141 {k σ ι : Type} [Field k] (A : MvPolynomial ι k) {D : ℕ}
    (hD : A.totalDegree ≤ D) (Q₀ : MvPolynomial σ k) (Q : ι → MvPolynomial σ k) :
    ∃ H : MvPolynomial σ k, ∀ (S : Type) [Field S] [Algebra k S] (z : σ → S), aeval z Q₀ ≠ 0 →
      aeval z H = aeval z Q₀ ^ D * aeval (fun i => aeval z (Q i) / aeval z Q₀) A := by
  classical
  refine ⟨∑ s ∈ A.support, C (A.coeff s) * (∏ i ∈ s.support, Q i ^ s i) * Q₀ ^ (D - s.degree), ?_⟩
  intro S _ _ z hz
  conv_rhs => rw [A.as_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_C, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s.degree ≤ D := (le_totalDegree hs).trans hD
  rw [Finsupp.prod]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  rw [← Nat.sub_add_cancel hs', pow_add, Nat.add_sub_cancel]
  field_simp

end w439130.w733592.w214604
