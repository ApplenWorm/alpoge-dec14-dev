import P.M74127

set_option autoImplicit false
noncomputable section
namespace w230523
open NumberField IntermediateField

theorem w281285 (c1 : v739701) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ : k →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : k, σ x = φ x := by
  obtain ⟨K, _, _, le, -, h⟩ := c1 k ∅ Set.finite_empty (by simp)
  let := (inclusion le).toAlgebra
  have : Algebra.IsAlgebraic k K := .tower_top (K := ℚ) k
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := K) φ
  obtain ⟨σ, hσ⟩ := h (ψ.restrictNormal' K)
  exact ⟨σ, fun x => (hσ (inclusion le x)).trans (ψ.restrictNormal_commutes K _)⟩

theorem v725549 (c1 : v739701) : w367924 := by
  intro k _ x η hx x0 w512593 w596062 h
  classical
  have w204261 : IsIntegral ℤ (⟨x, hx⟩ : k) := (isIntegral_algHom_iff (k.val.restrictScalars ℤ) Subtype.val_injective).1 w596062
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ w204261)
  have n0 : n ≠ 0 := by
    rintro rfl
    exact x0 (congrArg Subtype.val (Algebra.norm_eq_zero_iff.1 (hn.symm.trans (map_zero _))))
  have e := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (⟨x, hx⟩ : k))
  rw [← hn, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k.val)] at e
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine (le_of_le_of_eq ?_ e).trans (mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (g := fun _ => Real.exp η)
    (fun _ _ => norm_nonneg _) fun φ _ => ?_).trans ?_) (norm_nonneg _))
  · simpa using (show (1 : ℝ) ≤ |(n : ℝ)| by exact_mod_cast Int.one_le_abs n0)
  · obtain ⟨σ, hσ⟩ := w281285 c1 k φ
    exact hσ ⟨x, hx⟩ ▸ h σ
  · rw [Finset.prod_const, Real.exp_nat_mul, ← AlgHom.card ℚ k ℂ]
    exact pow_le_pow_right₀ (Real.one_le_exp w512593) (Finset.card_le_univ _)

open MvPolynomial in
theorem shift (k : Type) [Field k] [Algebra k ℂ] {x : ℂ} (h : Transcendental k x) (n : ℕ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : k, σ (algebraMap k ℂ a) = algebraMap k ℂ a) ∧ σ x = x + n := by
  obtain ⟨t, ht, w573381⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x})
    ((algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set ℂ))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ w573381
  let e : MvPolynomial t k ≃ₐ[k] MvPolynomial t k := .ofAlgHom (aeval fun i => X i + C (n : k))
    (aeval fun i => X i - C (n : k))
    (by ext1; simp) (by ext1; simp)
  obtain ⟨σ, H⟩ : ∃ σ : ℂ ≃+* ℂ, ∀ p, σ (aeval Subtype.val p) = aeval Subtype.val (e p) :=
    ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (w573381.1.aevalEquiv.symm.trans (e.trans w573381.1.aevalEquiv)).toRingEquiv, fun p => by
      rw [← w573381.1.algebraMap_aevalEquiv, ← w573381.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap]
      simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]⟩
  exact ⟨σ, fun a => by simpa [e] using H (C a), by simpa [e] using H (X ⟨x, ht rfl⟩)⟩

theorem v414535 (c1 : v739701) : w459039 := by
  intro k _ κ _ x S h
  have alg : ∀ y ∈ Set.range x, IsIntegral k y := by
    rintro _ ⟨i, rfl⟩
    refine IsAlgebraic.isIntegral (not_not.1 fun tr => ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x i + n)
      (fun a b h => Nat.cast_injective (add_left_cancel h)) (fun n => ?_) (S.finite_toSet.image (· i))
    obtain ⟨σ, h1, h2⟩ := shift k tr n
    exact ⟨_, h σ fun a ha => h1 ⟨a, ha⟩, h2⟩
  have := finiteDimensional_adjoin alg
  have : FiniteDimensional ℚ ((adjoin k (Set.range x)).restrictScalars ℚ) :=
    (Module.Finite.trans k _ : Module.Finite ℚ (adjoin k (Set.range x)))
  have mem := fun i => subset_adjoin k _ (Set.mem_range_self (f := x) i)
  refine ⟨_, this, fun a ha => (adjoin k (Set.range x)).algebraMap_mem ⟨a, ha⟩,
    (Module.finrank_mul_finrank ℚ k (adjoin k (Set.range x))).symm.trans_le (Nat.mul_le_mul_left _ ?_), mem⟩
  rw [← AlgHom.card k _ ℂ]
  refine Finset.card_le_card_of_injOn (fun φ i => φ ⟨x i, mem i⟩) (fun φ _ => ?_) fun φ _ ψ _ e =>
    algHom_ext_of_eq_adjoin k rfl ?_
  · obtain ⟨σ, hσ⟩ := w281285 c1 ((adjoin k (Set.range x)).restrictScalars ℚ) (φ.restrictScalars ℚ)
    convert h σ fun a ha => (hσ (algebraMap k (adjoin k (Set.range x)) ⟨a, ha⟩)).trans (φ.commutes _) using 1
    exact Finset.mem_coe.trans (iff_of_eq (congrArg _ (funext fun i => (hσ ⟨x i, mem i⟩).symm)))
  · rintro _ ⟨i, rfl⟩
    exact congrFun e i

end w230523
