import Mathlib

namespace w595962

open Module MvPolynomial IntermediateField

theorem w478772 {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype ι] {D : ℕ} {x : ι → Ω}
    (h : ∀ i, ∃ P : Polynomial E, P ≠ 0 ∧ P.natDegree ≤ D ∧ Polynomial.aeval (x i) P = 0) :
    FiniteDimensional E (adjoin E (Set.range x)) ∧ finrank E (adjoin E (Set.range x)) ≤ D ^ Fintype.card ι := by
  classical
  have hint : ∀ i, IsIntegral E (x i) := fun i => by
    obtain ⟨P, hP, -, hx⟩ := h i
    exact (isAlgebraic_iff_isIntegral.mp ⟨P, hP, hx⟩)
  have w313712 : ∀ i, finrank E E⟮x i⟯ ≤ D := fun i => by
    obtain ⟨P, hP, hD, hx⟩ := h i
    rw [adjoin.finrank (hint i)]
    exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (x i) hP hx)).trans hD
  refine ⟨finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i), ?_⟩
  have key : ∀ s : Finset ι, finrank E (adjoin E (x '' (s : Set ι))) ≤ D ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot,
        Finset.card_empty, pow_zero]
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, adjoin_union,
        Finset.card_insert_of_notMem ha, pow_succ']
      exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (w313712 a) ih)
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

theorem w361009 {L F F' ι : Type} [Field L] [Field F] [Field F'] [Algebra L F] [Algebra L F']
    (ρ : MvPolynomial ι L →ₐ[L] F) (ρ' : MvPolynomial ι L →ₐ[L] F') (h : RingHom.ker ρ = RingHom.ker ρ') (o : ι) :
    ∃ φ : adjoin L (Set.range fun c => ρ (X c) / ρ (X o)) →ₐ[L] F',
      ∀ c, φ ⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ = ρ' (X c) / ρ' (X o) := by
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let Q := MvPolynomial ι L ⧸ RingHom.ker ρ
  let k : Q →ₐ[L] F := Ideal.kerLiftAlg ρ
  let k' : Q →ₐ[L] F' := (Ideal.kerLiftAlg ρ').comp (Ideal.quotientEquivAlgOfEq L h).toAlgHom
  have hk : Function.Injective k := Ideal.kerLiftAlg_injective ρ
  have hk' : Function.Injective k' :=
    (Ideal.kerLiftAlg_injective ρ').comp (Ideal.quotientEquivAlgOfEq L h).injective
  let a : FractionRing Q →ₐ[L] F := IsFractionRing.liftAlgHom hk
  let a' : FractionRing Q →ₐ[L] F' := IsFractionRing.liftAlgHom hk'
  let r : ι → FractionRing Q := fun c =>
    algebraMap Q _ (Ideal.Quotient.mk _ (X c)) / algebraMap Q _ (Ideal.Quotient.mk _ (X o))
  have ha : ∀ c, a (r c) = ρ (X c) / ρ (X o) := fun c => by
    simp only [a, r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have ha' : ∀ c, a' (r c) = ρ' (X c) / ρ' (X o) := fun c => by
    simp only [a', r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hle : adjoin L (Set.range fun c => ρ (X c) / ρ (X o)) ≤ a.fieldRange := by
    rw [adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨r c, ha c⟩
  refine ⟨(a'.comp (AlgEquiv.ofInjectiveField a).symm.toAlgHom).comp (inclusion hle), fun c => ?_⟩
  rw [← ha' c]
  refine congrArg a' ((AlgEquiv.symm_apply_eq (AlgEquiv.ofInjectiveField a)).mpr (Subtype.ext ?_))
  exact (ha c).symm

end w595962
