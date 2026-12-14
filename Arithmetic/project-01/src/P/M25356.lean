module
public import P.M32201
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open Module

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  [Algebra L L']

private theorem w903867
    (h : w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    {n : ℕ} (x : Fin n → K) (hx : LinearIndependent L x) : LinearIndependent L' (algebraMap K K' ∘ x) := by
  have e1 : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  obtain ⟨-, h2, -⟩ := h
  rw [e1, e2] at h2
  exact h2 n x hx

private theorem w618232 {g : ℕ} (u : Fin g → K) (m : Fin g →₀ ℕ) (a : L') :
    MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.monomial m a) =
      algebraMap L' K' a * algebraMap K K' (MvPolynomial.aeval u (MvPolynomial.monomial m (1 : L))) := by
  simp [MvPolynomial.aeval_monomial, map_finsuppProd]

private theorem w630642
    (h : w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    {g : ℕ} {u : Fin g → K} (hu : AlgebraicIndependent L u) : AlgebraicIndependent L' (algebraMap K K' ∘ u) := by
  classical
  refine algebraicIndependent_iff.2 fun P hP => ?_
  set s := P.support
  let e := s.equivFin
  let y : Fin s.card → K := fun j => MvPolynomial.aeval u (MvPolynomial.monomial (e.symm j : Fin g →₀ ℕ) (1 : L))
  have hy : LinearIndependent L y := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    have h0 : MvPolynomial.aeval u (∑ i, MvPolynomial.monomial (e.symm i : Fin g →₀ ℕ) (c i)) = 0 := by
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, Algebra.smul_def, MvPolynomial.aeval_monomial, map_one, one_mul]
    have hz := algebraicIndependent_iff.1 hu _ h0
    have := congrArg (fun p : MvPolynomial (Fin g) L => p.coeff (e.symm j : Fin g →₀ ℕ)) hz
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun hh => hij (e.symm.injective (Subtype.ext hh))
    · simp
  have hy' := Fintype.linearIndependent_iff.1 (w903867 h y hy)
  have hsum : ∑ j, P.coeff (e.symm j : Fin g →₀ ℕ) • (algebraMap K K' ∘ y) j = 0 := by
    have hs : ∑ j, P.coeff (e.symm j : Fin g →₀ ℕ) • (algebraMap K K' ∘ y) j =
        ∑ m ∈ s, MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.monomial m (P.coeff m)) := by
      rw [← Finset.sum_coe_sort s, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w618232 (L := L), Algebra.smul_def]
      rfl
    rw [hs, ← map_sum, ← MvPolynomial.as_sum]
    exact hP
  ext m
  by_cases hm : m ∈ s
  · have := hy' _ hsum (e ⟨m, hm⟩)
    simpa using this
  · simpa [s] using hm

private theorem w652438
    (h : w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    {g : ℕ} (u : Fin g → K) {f : K} (hf : f ∈ IntermediateField.adjoin L (Set.range u)) :
    algebraMap K K' f ∈ IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u)) := by
  set F' := IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))
  have hle : (IntermediateField.adjoin L (Set.range u)).toSubfield ≤ F'.toSubfield.comap (algebraMap K K') := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K K' (algebraMap L K a) ∈ F'
      have ha : algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a) := by
        simpa using RingHom.congr_fun h.1 a
      rw [ha]
      exact F'.algebraMap_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  exact hle hf

public theorem w374868 : w120827 := by
  intro L K L' K' _ _ _ _ _ _ _ _ g δ u h hu hfin w795580
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  set F' := IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))
  let b := Module.finBasis F K
  set V : Submodule F' K' := Submodule.span F' (Set.range (algebraMap K K' ∘ b))
  have hK : ∀ k : K, algebraMap K K' k ∈ V := by
    intro k
    rw [← b.sum_repr k, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hm := V.smul_mem (⟨algebraMap K K' (b.repr k i), w652438 h u (b.repr k i).2⟩ : F')
      (Submodule.subset_span ⟨i, rfl⟩)
    simpa [Algebra.smul_def] using hm
  have hmul : ∀ x y : K', x ∈ V → y ∈ V → x * y ∈ V := by
    intro x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_le.2 ?_ hxy
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    simpa using hK (b i * b j)
  have h1 : (1 : K') ∈ V := by simpa using hK 1
  let T : Subalgebra F' K' := V.toSubalgebra h1 hmul
  haveI w359748 : FiniteDimensional F' V := FiniteDimensional.span_of_finite F' (Set.finite_range _)
  haveI : FiniteDimensional F' T := Subalgebra.finiteDimensional_toSubmodule.1 w359748
  have w291879 : IsField T :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap F' T).injective).1 (Field.toIsField F')
  let E := T.toIntermediateField' w291879
  have w264725 : ∀ x : K', x ∈ V := by
    have htop : (⊤ : Subfield K') ≤ E.toSubfield := by
      rw [← h.2.2, Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
      · exact E.algebraMap_mem (⟨algebraMap L' K' a, F'.algebraMap_mem a⟩ : F')
      · exact hK k
    exact fun x => htop (Subfield.mem_top x)
  have hV : V = ⊤ := eq_top_iff.2 fun x _ => w264725 x
  refine ⟨w630642 h hu, Module.Finite.equiv (LinearEquiv.ofTop V hV), ?_⟩
  rw [← (LinearEquiv.ofTop V hV).finrank_eq]
  exact (finrank_range_le_card _).trans (by simpa using w795580)

end w439130.w611278.w681870.w247410
