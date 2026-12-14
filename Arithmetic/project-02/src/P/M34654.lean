import P.M52120
noncomputable section
namespace w439130.w618655.w237453
open MvPolynomial w902588 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem w166291 (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem w418090 (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem w883309 (hP : w975403) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (w455305 D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.w069986 p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem w507645 (hC : w325526) (w513159 : w300994) (hP : w975403) [w030724 ℂ K] (u v : K)
    (D : ℕ) (hu : w668302 ℂ u < D) (w573381 : w668302 ℂ v < D)
    (H : ∀ y, aeval ![u, v] (w455305 D y) = 0 → y (0, 0) = 0) : ∃ P : w877358 ℂ K, P.v494659 1 u ∧ P.v494659 1 v := by
  have H' := w883309 hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, w441061, w110546, w579870⟩ := w492460 hC w513159 hP u v hnc
    have w736210 : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((w441061 G).2 dvd_rfl)
    let A := (Algebra.adjoin ℂ (Set.range ![u, v])).toSubring
    have hmem : ∀ j, ![u, v] j ∈ A := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
    let I : Ideal A := Ideal.span {⟨u, hmem 0⟩, ⟨v, hmem 1⟩}
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
      have ha : (a : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := a.2
      have hb : (b : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := b.2
      rw [← MvPolynomial.aeval_range] at ha hb
      obtain ⟨w342685, hqa⟩ := ha
      obtain ⟨w477336, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (w342685 * X 0 + w477336 * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] w342685 = a := hqa
        have e2 : aeval ![u, v] w477336 = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (w441061 _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, w736210, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have w713276 : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : w877358 ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), w713276⟩
    have w112245 : ∀ j, P.v494659 1 (![u, v] j) := fun j =>
      w154486 hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, w112245 0, w112245 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (w166291 0 j c).trans hD) (by simp [hc])
      rw [w418090] at this; exact neg_eq_zero.1 this
    have w579870 : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (w166291 1 j d).trans hD) (by simp [hd])
      rw [w418090] at this; exact neg_eq_zero.1 this
    haveI := hC.w807625 ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (w877358 ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, w579870, map_zero]

end w439130.w618655.w237453
