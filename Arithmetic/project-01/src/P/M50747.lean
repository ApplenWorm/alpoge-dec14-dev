module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial

private theorem w494906 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem w174770 {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w979332 : w178122 := by
  intro κ K τ _ _ _ _ x hx
  classical
  have hex : ∃ n, ∃ P : MvPolynomial τ κ, P ≠ 0 ∧ aeval x P = 0 ∧ P.totalDegree = n := by
    rw [algebraicIndependent_iff] at hx
    push Not at hx
    obtain ⟨P, hPx, hP0⟩ := hx
    exact ⟨_, P, hP0, hPx, rfl⟩
  obtain ⟨P, hP0, hPx, w513159⟩ := Nat.find_spec hex
  have w159613 : ∀ Q : MvPolynomial τ κ, Q ≠ 0 → aeval x Q = 0 → P.totalDegree ≤ Q.totalDegree := by
    intro Q hQ hQx
    rw [w513159]
    exact Nat.find_min' hex ⟨Q, hQ, hQx, rfl⟩
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ P.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : P = C (P.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : τ →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra w713276
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr w713276) j])
    have h0 : P.coeff 0 = 0 := by
      rw [hC, aeval_C] at hPx
      exact (map_eq_zero_iff _ (algebraMap κ K).injective).mp hPx
    exact hP0 (by rw [hC, h0, map_zero])
  refine ⟨P, hPx, i, fun hQx => ?_⟩
  have hbound : ∀ t ∈ (pderiv i P).support, (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro t ht
    rw [mem_support_iff, w494906] at ht
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
    rwa [w174770] at h
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have w846707 : s - Finsupp.single i 1 ∈ (pderiv i P).support := by
    rw [mem_support_iff, w494906, hs']
    exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
  have hpos := hbound _ w846707
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro t ht
    have := hbound t ht
    omega
  have w307765 : pderiv i P ≠ 0 := fun h => by rw [h] at w846707; simp at w846707
  have := w159613 _ w307765 hQx
  omega

end w439130.V.w972680
