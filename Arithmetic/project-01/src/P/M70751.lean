module
public import P.M19511

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] {g : ℕ} {s : w267866}

public theorem w340221.eq (h : w340221) (j : E →ₐ[w687479] F) {φ ψ : E} {x T : Fin g → E}
    (e : v489398 w687479 φ x = v489398 w687479 ψ T) : v489398 w687479 (j φ) (j ∘ x) = v489398 w687479 (j ψ) (j ∘ T) := by
  have := (h w687479 E w687479 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [v489398, add_neg_eq_zero] using e)
  simpa [v489398, add_neg_eq_zero] using this

private theorem w970428 (j : E ≃ₐ[w687479] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : w012146 v T) :
    w012146 (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[w687479] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin w687479 (Set.range T)).map (j : E →ₐ[w687479] F) = adjoin w687479 (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin w687479 (Set.range T)).equivMap (j : E →ₐ[w687479] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map w687479 w687479 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem w573435 (h : w340221) (j : E ≃ₐ[w687479] F) (φ : E) (x : Fin g → E) :
    w922246 s φ x ≤ w922246 s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨w573381, T, ψ, hT, e, ht⟩ => w951813 ⟨w573381.v663963 (j.symm : F →ₐ[w687479] E), j ∘ T, j ψ,
    w970428 j hT, h.eq (j : E →ₐ[w687479] F) e, by simpa using ht⟩

private theorem v904578 (c : w687479) (φ : E) (x : Fin g → E) :
    s.v c * w922246 s φ x ≤ w922246 s (algebraMap w687479 E c * φ) x := by
  simp only [w922246.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨w573381, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine w951813 ⟨w573381, T, algebraMap w687479 E c * ψ, hT, ?_, by rw [map_mul, w573381.const, ht]⟩
  simp only [v489398, mul_smul] at e ⊢
  rw [e]

public theorem w579823 : w574995 := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (v904578 c φ x), fun j => le_antisymm ?_ (w573435 h j φ x)⟩
  · have := mul_le_mul_right (v904578 (s := s) c⁻¹ (algebraMap w687479 E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using w573435 (s := s) h j.symm (j φ) (j ∘ x)

end w439130.w611278.Dual
