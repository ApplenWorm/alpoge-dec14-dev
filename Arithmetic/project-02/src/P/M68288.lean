import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w956073 : w210432 := by
  intro ext wt F M σ _ _ _ x q hx hq
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (s := range x) hx.to_subtype_range
  have hq' : ∀ y : t, Function.extend x q 1 y.1 ≠ 0 := fun y => by
    rw [Function.extend_def]
    split_ifs
    exacts [hq _, one_ne_zero]
  obtain ⟨w, hw⟩ := wt F t 1 _ hq'
  have h1 : nonZeroDivisors (MvPolynomial t F) ≤ w.supp.primeCompl := fun P hP (h : w P = 0) => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 (nonZeroDivisors.ne_zero hP)
    have := Finset.sup_le_iff.1 ((hw P).symm.trans h).le α (MvPolynomial.mem_support_iff.2 hα)
    rw [Valuation.one_apply_of_ne_zero hα, one_mul, nonpos_iff_eq_zero] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hq' i)) this
  have := hb.isAlgebraic_field
  obtain ⟨v, w573381⟩ := ext _ M ((w.extendToLocalization h1 (FractionRing _)).comap hb.1.aevalEquivField.symm.toRingHom)
  have h2 : ∀ α (c : F), c ≠ 0 → v (MvPolynomial.aeval ((↑) : t → M) (MvPolynomial.monomial α c)) =
      α.prod fun i n => Function.extend x q 1 i.1 ^ n := fun α c hc => by
    rw [← hb.1.aevalEquivField_algebraMap_apply_coe]
    refine (w573381 (hb.1.aevalEquivField _)).trans ?_
    simp [hw, MvPolynomial.support_monomial, hc, Valuation.one_apply_of_ne_zero hc]
  refine ⟨v, fun c hc => by simpa using h2 0 c hc, fun i => ?_⟩
  simpa [MvPolynomial.aeval_monomial, hx.injective.extend_apply] using
    h2 (Finsupp.single ⟨x i, ht ⟨i, rfl⟩⟩ 1) 1 one_ne_zero

end w439130.w034418.v610620
