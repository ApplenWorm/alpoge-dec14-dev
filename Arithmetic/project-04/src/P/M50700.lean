import P.M37035

noncomputable section

namespace w439130.w705092.Cone.w063329
open MvPolynomial Module w439130.V.w618655 w374723 IntermediateField

private theorem w826441 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (S : Set Ω)
    [FiniteDimensional F (adjoin F S)] (a : Ω) (ha : IsIntegral F a) :
    finrank F (adjoin F (insert a S)) ≤ finrank F (adjoin F S) * (minpoly F a).natDegree := by
  have hK : IsIntegral (adjoin F S) a := ha.tower_top
  have : FiniteDimensional (adjoin F S) (adjoin (adjoin F S) {a}) := adjoin.finiteDimensional hK
  have : Module.Free (adjoin F S) (adjoin (adjoin F S) {a}) := Module.Free.of_divisionRing _ _
  have h1 : adjoin F (insert a S) = (adjoin (adjoin F S) {a}).restrictScalars F := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  rw [h1]
  have h2 : finrank F ((adjoin (adjoin F S) {a}).restrictScalars F) =
      finrank F (adjoin F S) * finrank (adjoin F S) (adjoin (adjoin F S) {a}) :=
    (Module.finrank_mul_finrank F (adjoin F S) (adjoin (adjoin F S) {a})).symm
  rw [h2]
  apply Nat.mul_le_mul_left
  rw [adjoin.finrank hK]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F (adjoin F S) a)
      (Polynomial.map_ne_zero (minpoly.ne_zero ha)) |>.trans (Polynomial.natDegree_map_le)

private theorem w478772 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (s : ℕ) (V : Set Ω)
    (hV : V.Finite) (hint : ∀ v ∈ V, IsIntegral F v ∧ (minpoly F v).natDegree ≤ s) :
    FiniteDimensional F (adjoin F V) ∧ finrank F (adjoin F V) ≤ s ^ V.ncard := by
  induction V, hV using Set.Finite.induction_on with
  | empty => rw [adjoin_empty]; exact ⟨inferInstance, by simp⟩
  | @insert a S haS hS ih =>
    obtain ⟨hfin, hle⟩ := ih fun v w573381 => hint v (Set.mem_insert_of_mem a w573381)
    obtain ⟨ha, w795580⟩ := hint a (Set.mem_insert a S)
    have : Finite (insert a S : Set Ω) := (hS.insert a).to_subtype
    refine ⟨finiteDimensional_adjoin fun v w573381 => (hint v w573381).1, ?_⟩
    rw [Set.ncard_insert_of_notMem haS hS, pow_succ]
    exact (w826441 S a ha).trans (Nat.mul_le_mul hle w795580)

theorem w710404 {F Ω : Type} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (V : Set Ω) (hV : V.Finite) (s : ℕ)
    (w432456 : ∀ v ∈ V, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ V) :
    FiniteDimensional F (IntermediateField.adjoin F V) ∧ IsGalois F (IntermediateField.adjoin F V) ∧
      finrank F (IntermediateField.adjoin F V) ≤ s ^ V.ncard := by
  have hint : ∀ v ∈ V, IsIntegral F v := fun v w573381 => by
    obtain ⟨q, hq, -, hqv, -⟩ := w432456 v w573381
    exact (isAlgebraic_iff_isIntegral).1 ⟨q, hq, hqv⟩
  obtain ⟨hfin, hle⟩ := w478772 s V hV fun v w573381 => by
    obtain ⟨q, hq, w795580, hqv, -⟩ := w432456 v w573381
    exact ⟨hint v w573381, (Polynomial.natDegree_le_of_dvd (minpoly.dvd F v hqv) hq).trans w795580⟩
  refine ⟨hfin, ?_, hle⟩
  classical
  set p : Polynomial F := ∏ v ∈ hV.toFinset, minpoly F v with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun v w573381 => minpoly.ne_zero (hint v (hV.mem_toFinset.1 w573381))
  have w181343 : p.rootSet Ω = V := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, hp, map_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨v, w573381, hyv⟩
      obtain ⟨q, -, -, hqv, w264725⟩ := w432456 v (hV.mem_toFinset.1 w573381)
      exact w264725 y (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd F v hqv) hyv)
    · intro hy
      exact ⟨y, hV.mem_toFinset.2 hy, minpoly.aeval F y⟩
  have hsplit : (p.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hsplit
  have : Normal F (adjoin F (p.rootSet Ω)) := Normal.of_isSplittingField p
  rw [← w181343]
  have : FiniteDimensional F (adjoin F (p.rootSet Ω)) := by rw [w181343]; exact hfin
  have : Algebra.IsSeparable F (adjoin F (p.rootSet Ω)) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end w439130.w705092.Cone.w063329
