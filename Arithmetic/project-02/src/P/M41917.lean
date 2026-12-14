import P.M37035

noncomputable section

namespace w439130.w705092.Cone.w505788
open MvPolynomial Module w439130.V.w618655 w374723

private theorem w192630 {K : Type} [Field K] [CharZero K] {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem w996701 (hD : V.w850248.w248227) (hE : V.w850248.w469660)
    {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K), w513250 D τ := by
  have hτ' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hτ
  obtain ⟨D, w629422, w637352⟩ := hD K ⊥ (Fin n) τ hτ'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun d : Derivation ℚ K K => d (τ j)) hc
    simpa [w192630, w637352] using this
  have w217862 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, d (τ i) • D i := by
      have h0 := hE K ⊥ K (Fin n) τ hτ' (d - ∑ i, d (τ i) • D i) ?_ ?_
      · exact sub_eq_zero.1 h0
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact Derivation.map_algebraMap _ q
      · intro i
        simp [w637352]
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli w217862, fun i j => ?_⟩
  simp [Basis.mk_apply, w637352]

end w439130.w705092.Cone.w505788
