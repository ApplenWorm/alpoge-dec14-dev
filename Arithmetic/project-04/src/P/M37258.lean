import P.M32806
import P.M81133
import P.M84149
set_option autoImplicit false

noncomputable section
namespace w258468.w610848.C
open w803620 Module Submodule Set MvPowerSeries TensorProduct
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] {q : ℕ}

theorem w796661 (h : v021549 k K) {z : Fin q → F} (hz : IsTranscendenceBasis k z) : v021549 k F := by
  let A := IntermediateField.adjoin k (range z)
  have := hz.isAlgebraic_field
  have : Module.Finite A (algebraicClosure A K).toSubalgebra := w803620.w695254.w440264 (v021549.top A h)
  have : Module.Finite A F := .of_injective ((IsScalarTower.toAlgHom A F K).codRestrict (algebraicClosure A K).toSubalgebra fun x =>
    mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x).algebraMap).toLinearMap fun a b e => (algebraMap F K).injective (congrArg Subtype.val e)
  have : Algebra.EssFiniteType k A := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (finite_range z))
  exact IntermediateField.fg_top_iff.2 (.comp k A F)
theorem w361913 (τ : F →ₐ[k] MvPowerSeries (Fin q) F) (c0 : ∀ f, constantCoeff (τ f) = f) {V : Submodule k K} (fg : V.FG) {M : ℕ}
    (z : ∀ n (u : Fin n → K) (c : Fin n → F), v762676 τ u c = 0 → ∑ i, u i ⊗ₜ[k] c i = 0) (h : ∀ s ∈ w380327 τ (V : Set K), s ≠ 0 → s.order ≤ M) :
    finrank k V ≤ (M + 1) ^ q * v857391 F (V : Set K) := by
  classical
  have : FiniteDimensional k V := Module.Finite.iff_fg.2 fg
  have : FiniteDimensional F (span F (V : Set K)) := by
    obtain ⟨T, rfl⟩ := fg
    rw [span_span_of_tower]
    infer_instance
  obtain ⟨u, m, li⟩ : ∃ u : Fin (finrank k V) → K, (∀ i, u i ∈ V) ∧ LinearIndependent k u :=
    ⟨fun i => finBasis k V i, fun i => (finBasis k V i).2, (finBasis k V).linearIndependent.map' V.subtype V.ker_subtype⟩
  have := w254386.up (F := F) (Γ := DegLex (Fin q →₀ ℕ)) (fun γ => AddMonoidHom.mk' (fun c => coeff (ofDegLex γ) (v762676 τ u c)) fun a b => by
      simp only [v762676, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]) (span F (V : Set K)) (fun γ c => ?_) (fun γ f c a => ?_) (fun c a => ?_)
    (Finset.univ.image fun a : Fin q → Fin (M + 1) => toDegLex (Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ))) ⊤ fun c _ γ a b => ?_
  · rw [finrank_top, finrank_fin_fun] at this
    exact this.trans (Nat.mul_le_mul_right _ (Finset.card_image_le.trans_eq (by simp)))
  · simp only [AddMonoidHom.mk'_apply, v762676, map_sum, coeff_C_mul, coeff_map]
    exact sum_mem fun i _ => by rw [mul_comm, ← Algebra.smul_def]; exact smul_mem _ _ (subset_span (m i))
  · have e : v762676 τ u (f • c) = MvPowerSeries.map (algebraMap F K) (τ f) * v762676 τ u c := by
      simp only [v762676, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_left_comm]
    show coeff _ (v762676 τ u (f • c)) = f • coeff _ (v762676 τ u c)
    rw [e, coeff_mul, Finset.sum_eq_single (0, ofDegLex γ) (fun p s n => ?_) fun n => (n (by simp)).elim, coeff_map, coeff_zero_eq_constantCoeff_apply, c0, Algebra.smul_def]
    replace s := Finset.HasAntidiagonal.mem_antidiagonal.1 s
    refine mul_eq_zero_of_right _ (a (toDegLex p.2) (Finsupp.DegLex.lt_iff.2 (.inl ?_)))
    rw [← s, map_add]
    exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero fun e => n (Prod.ext ((Finsupp.degree_eq_zero_iff _).1 e) (by rw [← s, (Finsupp.degree_eq_zero_iff _).1 e, zero_add])))
  · refine funext (Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := F) li) c ?_)
    simpa [smul_tmul'] using congrArg (TensorProduct.comm k K F) (z _ u c (MvPowerSeries.ext fun γ => a (toDegLex γ)))
  have d : (ofDegLex γ).degree ≤ M := not_lt.1 fun l => by
    have := (nat_le_order (n := M + 1) fun d s => by_contra fun n => s.not_ge (l.trans_le (Finsupp.DegLex.monotone_degree (b (toDegLex d) n)))).trans
      (h _ ⟨_, u, c, range_subset_iff.2 m, rfl⟩ fun e => a ((congrArg (coeff _) e).trans (map_zero _)))
    exact M.not_succ_le_self (by exact_mod_cast this)
  exact Finset.mem_image.2 ⟨fun i => ⟨ofDegLex γ i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans d)⟩, Finset.mem_univ _, congrArg toDegLex (Finsupp.equivFunOnFinite_symm_coe _)⟩
end w258468.w610848.C
