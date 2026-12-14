import Mathlib

set_option autoImplicit false

open MvPolynomial

namespace w341306.w376627

theorem v482476 {L : Type} [Field L] (O : ValuationSubring L) {a : L} (h : a ∈ O) : O.valuation a = 1 ↔ a ≠ 0 ∧ a⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun e => ⟨fun z => ?_, by rw [e, inv_one]⟩, fun ⟨n, l⟩ => le_antisymm ((O.valuation_le_one_iff a).2 h)
    ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 n))).1 l)⟩
  rw [z, map_zero] at e
  exact zero_ne_one e

theorem w029846 {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ} {τ : Fin p → K} (ind : AlgebraicIndependent k τ) {c : AlgebraicClosure K}
    (h : IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a))) c) :
    ∃ Q : Polynomial (MvPolynomial (Fin p) k), aeval τ Q.leadingCoeff ≠ 0 ∧
      Q.eval₂ ((algebraMap K (AlgebraicClosure K)).comp (aeval τ : MvPolynomial (Fin p) k →ₐ[k] K).toRingHom) c = 0 := by
  obtain ⟨P, P0, hP⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have i : AlgebraicIndependent k fun a => algebraMap K (AlgebraicClosure K) (τ a) :=
    ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  refine ⟨P.map i.aevalEquiv.symm.toRingEquiv.toRingHom, (map_ne_zero_iff _ ind).2 (Polynomial.leadingCoeff_ne_zero.2
    ((Polynomial.map_ne_zero_iff i.aevalEquiv.symm.injective).2 P0)), ?_⟩
  rw [Polynomial.eval₂_map, ← hP, Polynomial.aeval_def]
  refine congrArg (Polynomial.eval₂ · c P) (RingHom.ext fun z => ?_)
  obtain ⟨q, rfl⟩ := i.aevalEquiv.surjective z
  rw [i.algebraMap_aevalEquiv]
  exact (congrArg (fun r => algebraMap K (AlgebraicClosure K) (aeval τ r)) (i.aevalEquiv.symm_apply_apply q)).trans (aeval_algebraMap_apply _ τ q).symm

end w341306.w376627
