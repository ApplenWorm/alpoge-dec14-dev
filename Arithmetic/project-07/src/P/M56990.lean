module
public import P.M46447

@[expose] public section
namespace w387988

open IntermediateField

private theorem w612154 {K : Type} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (s a) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  set F := adjoin K (Set.range ((↑) : B → ℂ))
  let e := hB.1.aevalEquivField
  let t : F ≃+* F := e.symm.toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv B s)).trans e.toRingEquiv)
  have := hB.isAlgebraic_field
  have : IsAlgClosure F ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun a => ?_⟩
  have hc : ∀ b : K, algebraMap K ℂ b =
      algebraMap F ℂ (e (algebraMap _ (FractionRing (MvPolynomial B K))
        (MvPolynomial.C b : MvPolynomial B K))) := by
    intro b
    simp [e, hB.1.aevalEquivField_algebraMap_apply_coe]
  rw [hc, IsAlgClosure.equivOfEquiv_algebraMap, hc]
  congr 1
  simp [t]

theorem w219988 (p l : ℕ) [Fact p.Prime] (hl : l.Coprime p) :
    ∃ σ : ℂ ≃+* ℂ, σ (w996617 p) = w996617 p ^ l := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (w996617 p) p := by
    have h := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at h
    rw [w996617, h]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := w996617 p
  set E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ E := by
    change IsCyclotomicExtension {p} ℚ E.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.tower_top (A := ℚ) (hζ.isIntegral hp.pos)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set w269885 : E := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have w569504 : IsPrimitiveRoot w269885 p := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have w021973 : IsPrimitiveRoot (w269885 ^ l) p := w569504.pow_of_coprime l hl
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let f : E ≃ₐ[ℚ] E := (w569504.powerBasis ℚ).equivOfMinpoly (w021973.powerBasis ℚ) (by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← w569504.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← w021973.minpoly_eq_cyclotomic_of_irreducible hirr])
  have hf : f w269885 = w269885 ^ l := by
    have := (w569504.powerBasis ℚ).equivOfMinpoly_gen (w021973.powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← w569504.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← w021973.minpoly_eq_cyclotomic_of_irreducible hirr])
    simpa only [IsPrimitiveRoot.powerBasis_gen] using this
  obtain ⟨σ, hσ⟩ := w612154 f.toRingEquiv
  refine ⟨σ, ?_⟩
  have := hσ w269885
  simpa [hf] using this

end w387988
