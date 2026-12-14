module
public import P.M79652

@[expose] public section
namespace w439130.v875870.w098820

theorem w443019 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n d N E : ℕ}
    {τ : Fin n → K}
    [FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K]
    (β : Module.Basis (Fin d) (IntermediateField.adjoin k (Set.range τ)) K) {s : K} (hs : s ≠ 0) {f : Fin N → K}
    (hf : LinearIndependent k f) (Q : Fin N → Fin d → MvPolynomial (Fin n) k) (hQ : ∀ j a i, (Q j a).degreeOf i ≤ E)
    (w592256 : ∀ j a, (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K (s * f j * β a) : K) =
      MvPolynomial.aeval τ (Q j a)) : N ≤ d * (E + 1) ^ n := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range τ)) K := inferInstance
  let g : Fin N → (Fin d × (Fin n → Fin (E + 1)) → k) := fun j p =>
    (Q j p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (p.2 i : ℕ))
  have hg : LinearIndependent k g := by
    rw [Fintype.linearIndependent_iff] at hf ⊢
    intro c hc
    have w724196 : ∀ a, ∑ j, c j • Q j a = 0 := by
      intro a
      ext m
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero]
      by_cases hm : ∀ i, m i ≤ E
      · have h := congrFun hc (a, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
        simpa [g, Finset.sum_apply, Finsupp.equivFunOnFinite_symm_coe] using h
      · push Not at hm
        obtain ⟨i, hi⟩ := hm
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : (Q j a).coeff m = 0 := by
          by_contra h
          have := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr h)
          have := hQ j a i
          omega
        rw [h0, mul_zero]
    have w627932 : ∀ a, Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K
        (s * (∑ j, c j • f j) * β a) = 0 := by
      intro a
      have h1 := congrArg (MvPolynomial.aeval τ) (w724196 a)
      rw [map_sum, map_zero] at h1
      simp only [map_smul, ← w592256] at h1
      apply Subtype.val_injective
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      simp only [mul_smul_comm, smul_mul_assoc, LinearMap.map_smul_of_tower]
      push_cast
      simpa using h1
    have hy : s * (∑ j, c j • f j) = 0 := by
      apply (traceForm_nondegenerate (IntermediateField.adjoin k (Set.range τ)) K).1
      intro z
      have w579418 : Algebra.traceForm (IntermediateField.adjoin k (Set.range τ)) K (s * (∑ j, c j • f j)) = 0 :=
        β.ext fun a => by simpa [Algebra.traceForm_apply] using w627932 a
      rw [w579418]
      rfl
    exact hf c ((mul_eq_zero.mp hy).resolve_left hs)
  have hcard := hg.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun] using hcard

end w439130.v875870.w098820
