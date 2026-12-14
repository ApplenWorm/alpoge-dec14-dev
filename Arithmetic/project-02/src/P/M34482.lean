import P.M30414

noncomputable section

namespace w439130.w893729.Val

open scoped NNReal

theorem w188802 : w699803 := by
  intro w855606 k K _ _ _ _ _ w₀ φ
  obtain ⟨W, hW⟩ := w855606 K (AlgebraicClosure K) w₀
  have : Nonempty (K →ₐ[k] AlgebraicClosure K) := ⟨IsScalarTower.toAlgHom k K (AlgebraicClosure K)⟩
  obtain ⟨σ₀, -, w645331⟩ := Finset.exists_max_image Finset.univ
    (fun σ : K →ₐ[k] AlgebraicClosure K => W (σ φ)) Finset.univ_nonempty
  refine ⟨W.comap σ₀.toRingHom, fun a => ?_, fun i => ?_⟩
  · rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, ← hW,
      ← IsScalarTower.algebraMap_apply]
  · rw [← hW, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings (E := AlgebraicClosure K)]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rw [map_pow, map_pow, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact pow_le_pow_left' (w645331 σ (Finset.mem_univ _)) i

end w439130.w893729.Val
