module
public import P.M43313

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

theorem w014692 {n k : ℕ} (hn : 0 < n) (μ : Fin n →₀ ℕ) (hμ : μ.degree = n * k) :
    ∃ j, k ≤ μ j := by
  by_contra h
  push Not at h
  have w713276 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ j, μ j < ∑ _j : Fin n, k := Finset.sum_lt_sum_of_nonempty w713276 fun j _ => h j
  rw [← Finsupp.degree_eq_sum, hμ] at hlt
  simp at hlt

theorem w681796 {K : Type} [Field K] {n k : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (w513829 : ∀ j, X j ^ k ∈ J) (μ : Fin n →₀ ℕ) (c : K) {j : Fin n} (hj : k ≤ μ j) : monomial μ c ∈ J := by
  have hle : Finsupp.single j k ≤ μ := Finsupp.single_le_iff.mpr hj
  have hμ : monomial μ c = X j ^ k * monomial (μ - Finsupp.single j k) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hμ]
  exact J.mul_mem_right _ (w513829 j)

theorem w396009 : w270381 := by
  intro K _ n k J hn w513829 q hq
  rw [q.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hd : μ.degree = n * k := by
    have := hq (mem_support_iff.mp hμ)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨j, hj⟩ := w014692 hn μ hd
  exact w681796 J w513829 μ _ hj

end w439130.w408040.w064542
