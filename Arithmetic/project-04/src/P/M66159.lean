import Mathlib
set_option autoImplicit false

namespace w258468.w069090.Y
open MvPolynomial Cardinal
variable (k K : Type) [Field k] [Countable k] [Field K] [Algebra k K] [IsAlgClosed K] [Uncountable K]
theorem v602423 (E : Type) [Field E] [Algebra k E] [Countable E] : Nonempty (E →ₐ[k] K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k K
  have : Infinite t := not_finite_iff_infinite.1 fun _ => (aleph0_lt_mk (α := K)).not_ge
    ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ ht).trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  obtain ⟨e⟩ := nonempty_embedding_nat s
  have w573381 := ht.1.comp _ (e.trans (Infinite.natEmbedding t)).injective
  let f := (aeval (R := k) (Subtype.val ∘ e.trans (Infinite.natEmbedding t))).comp hs.1.aevalEquiv.symm.toAlgHom
  have w379032 : Function.Injective f := (algebraicIndependent_iff_injective_aeval.1 w573381).comp hs.1.aevalEquiv.symm.injective
  letI := f.toRingHom.toAlgebra
  have : FaithfulSMul (Algebra.adjoin k (Set.range (Subtype.val : s → E))) K := (faithfulSMul_iff_algebraMap_injective _ _).2 w379032
  have : IsScalarTower k (Algebra.adjoin k (Set.range (Subtype.val : s → E))) K := .of_algebraMap_eq fun c => (f.commutes c).symm
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := Algebra.adjoin k (Set.range (Subtype.val : s → E))) (S := E) (M := K)).restrictScalars k⟩
theorem gen {ι : Type} [Countable ι] (p : Ideal (MvPolynomial ι k)) [p.IsPrime] : ∃ η : ι → K, RingHom.ker (aeval (R := k) η) = p := by
  have : Countable (MvPolynomial ι k) := mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι k ⧸ p) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι k ⧸ p)) := mk_le_aleph0_iff.1 ((IsLocalization.cardinalMk_le (nonZeroDivisors (MvPolynomial ι k ⧸ p))).trans mk_le_aleph0)
  obtain ⟨φ⟩ := v602423 k K (FractionRing (MvPolynomial ι k ⧸ p))
  let ψ := φ.comp ((IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ p) _).comp (Ideal.Quotient.mkₐ k p))
  refine ⟨ψ ∘ X, Ideal.ext fun a => ?_⟩
  rw [← aeval_unique ψ, RingHom.mem_ker]
  exact (map_eq_zero φ).trans ((IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial ι k ⧸ p)).trans Ideal.Quotient.eq_zero_iff_mem)
end w258468.w069090.Y
