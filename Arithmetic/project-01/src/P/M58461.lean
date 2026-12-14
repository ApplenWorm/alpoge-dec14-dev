import P.M91209
import P.M92609
set_option autoImplicit false
noncomputable section
open w439130 w439130.V.w052580
namespace w341306

theorem w304814 : w733592.v719383 → w752521 → w799124 := by
  intro w000881 w197245 k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (w197245 k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (w000881 k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => w172914 k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have w918091 : w733592.v440608 k m τ (f * 1) = 0 := h0
    have h3 : ev (w733592.v440608 k m τ (f * 1)) = 0 := by rw [w918091, map_zero]
    rw [w733592.v440608, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show w733592.v440608 k m τ (f * τ i) = τ i • w733592.v440608 k m τ (f * 1)
    rw [w733592.v440608, w733592.v440608, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, w573381⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => w303645.v616541 O f ρ _ _ hu hρ fun e => w573381 _, fun a e i => hz _, ?_⟩
    have h := w303645.v891008 (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => w303645.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end w341306
