import P.M36082

noncomputable section

open w439130.V.w052580

namespace w439130.w733592.w214604

theorem w387302 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)
    {ι : Type} [Fintype ι] (a : ι → K) : ∃ (Q : MvPolynomial (Fin (Y.M + 1)) k)
      (P : ι → MvPolynomial (Fin (Y.M + 1)) k), MvPolynomial.aeval Y.x Q ≠ 0 ∧
        ∀ i, a i * MvPolynomial.aeval Y.x Q = MvPolynomial.aeval Y.x (P i) := by
  classical
  have h : ∀ i, ∃ P Q : MvPolynomial (Fin (Y.M + 1)) k, MvPolynomial.aeval Y.x Q ≠ 0 ∧
      a i * MvPolynomial.aeval Y.x Q = MvPolynomial.aeval Y.x P := by
    intro i
    have hi : a i ∈ IntermediateField.adjoin k (Set.range Y.x) := by
      rw [Y.w501751]
      exact IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp hi
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    change a i = MvPolynomial.aeval Y.x P / MvPolynomial.aeval Y.x Q at hrs
    by_cases hQ : MvPolynomial.aeval Y.x Q = 0
    · exact ⟨0, 1, by simp, by rw [hrs, hQ]; simp⟩
    · exact ⟨P, Q, hQ, by rw [hrs, div_mul_cancel₀ _ hQ]⟩
  choose P Q hQ hPQ using h
  refine ⟨∏ i, Q i, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← mul_assoc, hPQ]

theorem w131308 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {g : Fin n → K}
    (hg : AlgebraicIndependent k g) (ht : w502629 k K n) (a : K) :
    ∃ P : Polynomial (MvPolynomial (Fin n) k), MvPolynomial.aeval g P.leadingCoeff ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval g : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom a = 0 := by
  obtain ⟨s, hs⟩ := ht
  have hT : IsTranscendenceBasis k g :=
    hg.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have := hT.isAlgebraic
  obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range g)) a
  set e := hg.aevalEquiv
  have key : ∀ c, MvPolynomial.aeval g (e.symm c) =
      algebraMap (Algebra.adjoin k (Set.range g)) K c := fun c => by
    rw [← hg.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  refine ⟨p.map e.symm.toRingHom, ?_, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_injective e.symm.injective]
    change MvPolynomial.aeval g (e.symm p.leadingCoeff) ≠ 0
    rw [key]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  · rw [Polynomial.eval₂_map]
    have hcomp : (MvPolynomial.aeval g : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom.comp
        e.symm.toRingHom = algebraMap (Algebra.adjoin k (Set.range g)) K :=
      RingHom.ext key
    rw [hcomp, ← Polynomial.aeval_def, hpa]

theorem w986784 {F ι : Type} [Field F] [Finite ι] (P : ι → Polynomial F) :
    {r : ι → F | ∀ j, P j ≠ 0 ∧ (P j).eval (r j) = 0}.Finite := by
  classical
  refine (Set.Finite.pi (t := fun j => {x : F | P j ≠ 0 ∧ (P j).eval x = 0}) fun j => ?_).subset
    fun r hr => by simpa using hr
  by_cases h : P j = 0
  · simp [h]
  · exact (Polynomial.finite_setOfPred_isRoot h).subset fun x hx => hx.2

end w439130.w733592.w214604
