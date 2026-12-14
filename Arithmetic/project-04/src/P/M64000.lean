import Mathlib
set_option autoImplicit false

namespace w740347.w821864.Q
open IntermediateField
variable {k₀ : Type} (k : Type) {K σ Γ : Type} [Field k₀] [Field k] [Field K] [Algebra k₀ k] [Algebra k₀ K] [Algebra k K] [IsScalarTower k₀ k K]
theorem w573935 (s : Set K) [FiniteDimensional (adjoin k₀ s) K] : FiniteDimensional (adjoin k s) K := by
  letI : Algebra (adjoin k₀ s) (adjoin k s) :=
    (inclusion (show adjoin k₀ s ≤ (adjoin k s).restrictScalars k₀ from adjoin_le_iff.2 (subset_adjoin k s))).toRingHom.toAlgebra
  have : IsScalarTower (adjoin k₀ s) (adjoin k s) K := .of_algebraMap_eq fun _ => rfl
  exact .of_restrictScalars_finite (adjoin k₀ s) _ _
theorem w723335 {s : Set K} (h : s.Finite) [FiniteDimensional (adjoin k s) K] : (⊤ : IntermediateField k K).FG := by
  obtain ⟨t, e⟩ := fg_of_noetherian (⊤ : IntermediateField (adjoin k s) K)
  exact fg_def.2 ⟨s ∪ t, h.union t.finite_toSet, by rw [← adjoin_adjoin_left, e, restrictScalars_top]⟩
variable [Algebra.IsAlgebraic k₀ k]
theorem w724474 [CharZero k₀] (d : Derivation k₀ K K) : ∃ d' : Derivation k K K, ∀ a, d' a = d a := by
  have e : ∀ c, d (algebraMap k K c) = 0 := fun c => by
    have := d.map_aeval (minpoly k₀ c) (algebraMap k K c)
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left ((map_ne_zero _).2
      (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable _ c) (minpoly.aeval _ c)))
  exact ⟨.mk' ⟨⟨d, map_add d⟩, fun c a => by simp [Algebra.smul_def, e]⟩ d.leibniz, fun _ => rfl⟩
theorem w198202 {O : ValuationSubring K} (o : ∀ c, algebraMap k₀ K c ∈ O) (c : k) : algebraMap k K c ∈ O := by
  letI : Algebra k₀ O := ((algebraMap k₀ K).codRestrict O o).toAlgebra
  have : IsScalarTower k₀ O K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((Algebra.IsAlgebraic.isAlgebraic (R := k₀) c).isIntegral.algebraMap (B := K).tower_top (A := O))
  exact e ▸ y.2
open MvPolynomial in
theorem w031073 [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} (o : ∀ c, v (algebraMap k K c) ≤ 1) {u : σ → K}
    (h : ∀ P : MvPolynomial σ k₀, P ≠ 0 → v (aeval u P) = 1) (P : MvPolynomial σ k) (z : P ≠ 0) : v (aeval u P) = 1 := by
  have l : ∀ P : MvPolynomial σ k, v (aeval u P) ≤ 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simpa using o a
    | add a b s t => exact map_add (aeval u) a b ▸ v.map_add_le s t
    | mul_X a j s => simpa using mul_le_one' s (h _ (X_ne_zero j)).le
  letI := algebraMvPolynomial (R := k₀) (S := k) (σ := σ)
  obtain ⟨Q, q, T, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial σ k₀) P).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero z)
  refine (l P).antisymm (Eq.trans_le ?_ (mul_le_of_le_one_right' (l T)))
  rw [← map_mul, ← map_mul, ← e, ← h Q q]
  exact congrArg v (aeval_map_algebraMap k u Q).symm
end w740347.w821864.Q
