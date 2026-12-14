import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w577119 : w630729 := by
  intro hP k ι _ _ K _ _ y α d ε m q hy ind sp q0 hm
  let e := fun i => RatFunc.algEquivOfTranscendental (y i) (hy i)
  let _ : ∀ i, Algebra (RatFunc k) (K i) := fun i => ((algebraMap k⟮y i⟯ (K i)).comp (e i).toRingHom).toAlgebra
  have am : ∀ i (p : Polynomial k), algebraMap (RatFunc k) (K i) (algebraMap _ _ p) = aeval (y i) p := fun i p => by
    change algebraMap k⟮y i⟯ (K i) (e i _) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj := IsFractionRing.injective (Polynomial k) (RatFunc k)
  have ne : ∀ s : Polynomial k, s ≠ 0 → algebraMap _ (RatFunc k) s ≠ 0 := fun s hs => (map_ne_zero_iff _ inj).2 hs
  have li : LinearIndependent (RatFunc k) ε := Fintype.linearIndependent_iff.2 fun r hr j => by
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial k)) r
    choose p hp using hs
    have := ind p fun i => by
      have := congrFun (congrArg (algebraMap _ (RatFunc k) s.1 • ·) hr) i
      simp only [Finset.smul_sum, smul_smul, smul_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
      simpa only [← Algebra.smul_def s.1, ← hp, Algebra.smul_def (A := K i), am] using this
    have h := hp j
    rw [this, Pi.zero_apply, map_zero, Algebra.smul_def] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (ne _ (nonZeroDivisors.ne_zero s.2))
  have co : ∀ (u : ∀ i, K i) (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 →
      (∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
      u = ∑ j, ((algebraMap _ (RatFunc k) s)⁻¹ * algebraMap _ _ (p j)) • ε j := fun u p s hs h => by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [eq_inv_smul_iff₀ (ne s hs)]
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def (A := K i), am] using h i
  let B : Basis (Fin d) (RatFunc k) (∀ i, K i) := Basis.mk li fun u _ => by
    obtain ⟨p, s, hs, h⟩ := sp u
    rw [co u p s hs h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := Module.Finite.of_basis B
  have : ∀ i, FiniteDimensional (RatFunc k) (K i) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj (R := RatFunc k) (φ := K) i) (Function.surjective_eval i)
  have mat : Algebra.leftMulMatrix B α = (algebraMap _ (RatFunc k) q)⁻¹ • (algebraMap _ (RatFunc k)).mapMatrix m := by
    ext l j
    have h := co (α * ε j) (fun l => m l j) q q0 fun i => by rw [Pi.mul_apply, ← mul_assoc, hm]
    have hB : ∀ j, ε j = B j := fun j => (Basis.mk_apply _ _ j).symm
    simp only [hB] at h
    rw [Algebra.leftMulMatrix_eq_repr_mul, h, Basis.repr_sum_self]
    rfl
  have h1 := hP (RatFunc k) ι K α
  rw [Algebra.norm_eq_matrix_det B, mat, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin] at h1
  have nd : ∀ r : RatFunc k, r * algebraMap _ _ r.denom = algebraMap _ _ r.num := fun r => by
    rw [← eq_div_iff (ne _ r.denom_ne_zero), RatFunc.num_div_denom]
  refine ⟨fun i => (Algebra.norm (RatFunc k) (α i)).num, fun i => (Algebra.norm (RatFunc k) (α i)).denom, inj ?_,
    fun i => ⟨RatFunc.denom_ne_zero _, ?_⟩⟩
  · simp only [map_mul, map_prod, map_pow, ← nd, Finset.prod_mul_distrib, ← h1]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne q q0), one_pow, one_mul]
  · rw [← Algebra.norm_eq_of_ringEquiv (e i).toRingEquiv rfl, ← am, ← am, ← nd, map_mul]
    rfl

end w439130.w902588.w984841
