import P.M66415

namespace w439130.w705092.Core

open MvPolynomial Set

private theorem w660160 {n e T : ℕ} (K : Ideal (MvPolynomial (Fin n) ℂ))
    (hX : ∀ k, X k ^ e ∈ K) (hT : n * e ≤ T) (q : MvPolynomial (Fin n) ℂ) :
    ∃ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ T ∧ q - p ∈ K := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    by_cases hd : (d.sum fun _ m => m) ≤ T
    · exact ⟨monomial d a, (totalDegree_monomial_le d a).trans hd, by simp⟩
    · refine ⟨0, by simp, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, e ≤ d k := by
        by_contra h
        push Not at h
        apply hd
        calc (d.sum fun _ m => m) = ∑ k, d k := Finsupp.sum_fintype _ _ (by simp)
          _ ≤ ∑ _k : Fin n, e := Finset.sum_le_sum fun k _ => (h k).le
          _ = n * e := by simp
          _ ≤ T := hT
      have hm : monomial d a = X k ^ e * monomial (d - Finsupp.single k e) a := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hk)]
      rw [sub_zero, hm]
      exact K.mul_mem_right _ (hX k)
  | add p q hp hq =>
    obtain ⟨p₁, h₁, m₁⟩ := hp
    obtain ⟨p₂, h₂, m₂⟩ := hq
    refine ⟨p₁ + p₂, (totalDegree_add _ _).trans (max_le h₁ h₂), ?_⟩
    convert K.add_mem m₁ m₂ using 1
    ring

theorem w980512 : w277128 := by
  intro n r e l T g J hl hX hT q
  set W : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ {h | ∃ (β : Fin r → ℕ)
    (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧ h = s * ∏ i, g i ^ β i}
  set K := W ⊔ J.restrictScalars ℂ
  have w513829 : ∀ β : Fin r → ℕ, l ≤ ∑ i, β i → ∀ p, (∏ i, g i ^ β i) * p ∈ K := by
    intro β hβ p
    refine Submodule.mem_sup_right (J.mul_mem_right _ (hl (Ideal.pow_le_pow_right hβ ?_)))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  have key : ∀ d (β : Fin r → ℕ), l ≤ ∑ i, β i + d → ∀ p, (∏ i, g i ^ β i) * p ∈ K := by
    intro d
    induction d with
    | zero => intro β hβ p; exact w513829 β hβ p
    | succ d ih =>
      intro β hβ p
      by_cases w061750 : l ≤ ∑ i, β i
      · exact w513829 β w061750 p
      obtain ⟨p₀, hp₀, hp⟩ := w660160 _ hX hT p
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hp
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
      have hp' : p = p₀ + ∑ k, c k * g k + b := by rw [add_assoc, hab]; ring
      rw [hp', mul_add, mul_add]
      refine K.add_mem (K.add_mem ?_ ?_) ?_
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨β, p₀, (not_le.1 w061750).le, hp₀,
          mul_comm _ _⟩)
      · rw [Finset.mul_sum]
        refine K.sum_mem fun k _ => ?_
        set β' : Fin r → ℕ := β + Pi.single k 1 with hβ'
        have hsum : ∑ i, β' i = ∑ i, β i + 1 := by
          simp [hβ', Finset.sum_add_distrib]
        have w728137 : ∏ i, g i ^ β' i = (∏ i, g i ^ β i) * g k := by
          simp only [hβ', Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          congr 1
          rw [Fintype.prod_eq_single k fun i hi => by simp [hi]]
          simp
        have := ih β' (by omega) (c k)
        rw [w728137] at this
        convert this using 1
        ring
      · exact Submodule.mem_sup_right (J.mul_mem_left _ hb)
  have hq := key l 0 (by simp) q
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] at hq
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hq
  exact ⟨y, hy, by rw [← hyz, add_sub_cancel_left]; exact hz⟩

end w439130.w705092.Core
