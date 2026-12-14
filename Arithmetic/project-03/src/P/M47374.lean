module
public import P.M61493
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace w439130.v447140
open MvPolynomial

theorem w103809 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f)) = (f.coeff d : ℚ) := by
  rw [w440354, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi w759487
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) w759487
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem w273377 (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f)) = (f.coeff 0 : ℚ) := by
  rw [w440354, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ w802658
    simp [zero_pow w802658]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem w666996 {i : Fin 2} {v : Fin 2 → ℚ} (w573381 : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [w573381]

theorem w212696 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (w469865 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have w795580 := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree w029106, hd] at w795580
  have h1 : d = 1 := by exact_mod_cast w795580.symm
  omega

theorem w328592 : w659245 := by
  intro d f hd w469865 hirr
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr w029106
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast w212696 hd w469865 hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((w797842 hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f) with hG
    have w428092 : MvPolynomial.map (Int.castRingHom ℚ) (w742595 d f) = G * X 0 * X 1 := by
      simp [w742595, hG]
    rw [w428092]
    have w966046 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have w736210 : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := w666996 (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, w273377] at this
      exact hc0 this
    have w417284 : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := w666996 (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, w103809 hd.le] at this
        exact hlead this
      · have := w666996 (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have w922682 : Squarefree G := w241449 hd hirr
    have w494859 : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(w966046.irreducible.isRelPrime_iff_not_dvd.mpr w736210).symm, w922682, w966046.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr w417284).symm, w494859, hX1.squarefree⟩
  · have h := w909631 d f
    unfold w859874 at h ⊢
    unfold w742595
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end w439130.v447140
