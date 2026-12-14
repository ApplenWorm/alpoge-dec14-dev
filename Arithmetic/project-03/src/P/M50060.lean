module
public import P.M04309
public import P.M94467

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w894624 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) {x y : ℤ} {X : ℝ}
    (hx : |(x : ℝ)| ≤ X) (hy : |(y : ℝ)| ≤ X) : |(w206100 F x y : ℝ)| ≤ w859874 F * X ^ d := by
  unfold w206100 w859874
  rw [eval_eq', Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have w795580 : a.degree = d := by
    by_contra h
    exact (mem_support_iff.mp ha) (hF.coeff_eq_zero h)
  rw [← w795580, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  fin_cases i
  · simpa using hx
  · simpa using hy

theorem w667213 {d k Q R : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hdk : d ≤ k)
    (w937202 : R ≤ k) (hk : 2 ≤ k) (hL : 1 ≤ w859874 F) (hQ : (Q : ℝ) * Real.log (w859874 F) ≤ J) (j : w689035 R) :
    v665907 k Q J (w549034 F R j) := by
  have w513829 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)) hQ
  have small : ∀ P : MvPolynomial (w502142 R) ℤ, P.totalDegree ≤ k → (∀ a, |P.coeff a| ≤ 1) →
      v665907 k Q J P := fun P hP hc => ⟨hP, fun a => by
        rw [Liouville.w805544 (hc a), mul_zero]
        exact w513829⟩
  have diff : ∀ s t : w502142 R →₀ ℕ, s ≠ t → ∀ a,
      |(monomial s (1 : ℤ) - monomial t 1).coeff a| ≤ 1 := by
    intro s t hst a
    rw [coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hst | simp
  have hXm : ∀ i : w502142 R, (X i : MvPolynomial (w502142 R) ℤ) = monomial (Finsupp.single i 1) 1 :=
    fun _ => rfl
  rcases j with j | e
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 : w549034 F R (Sum.inl 0) = X (Sum.inl 2) - rename (w173391 R) F := rfl
      rw [h0]
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk))), fun a => ?_⟩
      have hinj : Function.Injective (w173391 R) := by
        intro i i' h
        simpa [w173391] using h
      have hc : |(((X (Sum.inl 2) - rename (w173391 R) F : MvPolynomial (w502142 R) ℤ).coeff a : ℤ) : ℝ)|
          ≤ w859874 F := by
        rw [coeff_sub, coeff_X]
        by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (w173391 R) = a
        · obtain ⟨u, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          have hr : (Sum.inl 2 : w502142 R) ∉ Set.range (w173391 R) := by
            rintro ⟨i, hi⟩
            fin_cases i <;> simp [w173391] at hi
          have w713276 : Finsupp.single (Sum.inl 2 : w502142 R) 1 ≠ u.mapDomain (w173391 R) := by
            intro h'
            have := congrArg (fun f => f (Sum.inl 2)) h'
            simp [Finsupp.mapDomain_of_notMem_range _ _ hr] at this
          simp only [w713276, ↓reduceIte, zero_sub, Int.cast_neg, abs_neg]
          exact Liouville.w180868 F u
        · push Not at h
          rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), sub_zero]
          split_ifs
          · simpa using hL
          · simpa using Liouville.w450468 F
      have h1 := Liouville.w406082 hL hc
      calc (Q : ℝ) * v023688 ((X (Sum.inl 2) - rename (w173391 R) F : MvPolynomial (w502142 R) ℤ).coeff a)
          ≤ Q * Real.log (w859874 F) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ J := hQ
    · have h0 : w549034 F R (Sum.inl 1) = X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4) := rfl
      rw [h0]
      refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X]; omega)))) ?_
      rw [hXm, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 1)) h'
      simp at this
  · have h0 : w549034 F R (Sum.inr e) = X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1)) :=
      rfl
    rw [h0]
    have he := e.isLt
    refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
      ((totalDegree_mul _ _).trans ?_))) ?_
    · refine (add_le_add (totalDegree_pow _ _) (totalDegree_X _).le).trans ?_
      rw [totalDegree_X]
      omega
    · rw [X_pow_eq_monomial, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 2)) h'
      simp at this

theorem w215290 {k Q R : ℕ} {J : ℝ} (hk : 1 ≤ k) (w513829 : 0 ≤ J) (j : ℕ) (f : w688348 R) :
    v665907 k Q J (w326793 R j f) := by
  have key : ∀ P : MvPolynomial (w502142 R) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) →
      v665907 k Q J P := fun P hP hc => ⟨hP.trans hk, fun a => by
        rw [Liouville.w805544 (hc a), mul_zero]
        exact w513829⟩
  have hX : ∀ i : w502142 R, v665907 k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1 : v665907 k Q J (1 : MvPolynomial (w502142 R) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> rcases f with f | e
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact h1
  · exact hX _
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact hX _
  · exact h1

end w439130.v447140
