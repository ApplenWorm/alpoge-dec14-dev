module
public import P.M39432

@[expose] public section

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

namespace w246993

theorem w050761 {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem v639272 {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (w513829 : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have w795580 : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at w795580
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := w050761 μ i hi
  have w220781 : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (w513829 _ (isHomogeneous_monomial _ w220781))

end w246993

theorem w494265 : w246993 := by
  intro K _ q N N' J hNN' w513829
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using w513829
  | succ k ih => exact w246993.v639272 J ih

end w439130.v861911.w418408
