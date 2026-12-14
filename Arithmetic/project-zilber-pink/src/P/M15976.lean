import Mathlib
import P.M33870
import P.M96595
import P.M73119

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma w548863 (z : ℂ) (Q : ℕ) (hQ : 0 < Q) (hz : z ^ Q = 1) :
    star z = z ^ (Q - 1) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have h1 : star z * z = 1 := by
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hn] at h
    rw [mul_comm]
    simpa using h
  have h2 : z * z ^ (Q - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    exact hz
  calc star z = star z * (z * z ^ (Q - 1)) := by rw [h2, mul_one]
    _ = (star z * z) * z ^ (Q - 1) := by ring
    _ = z ^ (Q - 1) := by rw [h1, one_mul]


theorem w531875 {K L L' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] {Q : ℕ} (hQ : 0 < Q) {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (v : {v : InfinitePlace K // v.IsReal}) (w573381 : v ∈ w685162 K L) :
    ∃ (φ : L' →+* ℂ) (c : Gal(L'/K)), φ.comp (algebraMap K L') = v.1.embedding ∧
      ComplexEmbedding.IsConj φ c ∧ c • ζ = ζ ^ (Q - 1) ∧ orderOf (c.restrictNormal L) = 2 := by
  set ι : K →+* ℂ := v.1.embedding with hι
  have w445336 : ComplexEmbedding.IsReal ι := isReal_iff.mp v.2
  obtain ⟨φ, hφ⟩ : ∃ φ : L' →+* ℂ, φ.comp (algebraMap K L') = ι := by
    let _ : Algebra K ℂ := ι.toAlgebra
    have : Algebra.IsAlgebraic K L' := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    refine ⟨(IsAlgClosed.lift (R := K) (M := ℂ) (S := L')).toRingHom, ?_⟩
    ext x
    exact (IsAlgClosed.lift (R := K) (M := ℂ) (S := L')).commutes x
  have hconj : (ComplexEmbedding.conjugate φ).comp (algebraMap K L') =
      φ.comp (algebraMap K L') := by
    ext x
    have := RingHom.congr_fun hφ x
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    simp only [RingHom.coe_comp, Function.comp_apply, ComplexEmbedding.conjugate_coe_eq, this]
    exact RingHom.congr_fun w445336 x
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ
    (ComplexEmbedding.conjugate φ) hconj.symm
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨φ, σ.symm, hφ, hc, ?_, ?_⟩
  · apply RingOfIntegers.ext
    apply φ.injective
    have hcoe : ((σ.symm • ζ : 𝓞 L') : L') = σ.symm (ζ : L') := rfl
    have hp : ∀ n : ℕ, ((ζ ^ n : 𝓞 L') : L') = (ζ : L') ^ n := fun n => by
      simp
    rw [hcoe, hc.eq, hp, map_pow]
    apply w548863 _ Q hQ
    rw [← map_pow, ← hp, hζ.pow_eq_one]
    simp
  · have hτ : ComplexEmbedding.IsConj (φ.comp (algebraMap L L')) (σ.symm.restrictNormal L) := by
      ext x
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply]
      rw [starRingEnd_apply, ← hc.eq]
      exact congrArg φ (AlgEquiv.restrictNormal_commutes σ.symm L x).symm
    have w330347 : (φ.comp (algebraMap L L')).comp (algebraMap K L) = v.1.embedding := by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      exact hφ
    have w713276 : σ.symm.restrictNormal L ≠ 1 :=
      (v900284.w440977 v _ _ w330347 hτ).mp w573381
    exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hτ w713276

theorem w526571 {K L' : Type} [Field K] [NumberField K] [Field L'] [NumberField L']
    [Algebra K L'] [IsGalois K L'] (H : Subgroup Gal(L'/K)) (φ : L' →+* ℂ) (c : Gal(L'/K))
    (hc : ComplexEmbedding.IsConj φ c) (w702812 : c ∈ H) :
    (InfinitePlace.mk (φ.comp (algebraMap (IntermediateField.fixedField H) L'))).IsReal := by
  rw [isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext x
  simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply]
  rw [starRingEnd_apply, ← hc.eq]
  congr 1
  exact (IntermediateField.mem_fixedField_iff H _).mp x.2 c w702812

end

end w507089

end v648205
