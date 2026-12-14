import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w580636 : w392514 := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j w462557 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨w109557, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, w000881⟩ := (hdiff L E p).2.2 m w109557
  have w159613 : v015178 w109557 τ = 1 := by
    unfold v015178
    rw [show (Matrix.of fun a i => w109557 a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => w172914 L p τ) = 1 := by
    rw [w000881 (fun _ => τ)]; simp [w159613]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => w172914 L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => w172914 L p (z a e)) = fun e => j a e • w172914 L p τ from funext (w462557 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [v440608, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have w778618 := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at w778618
  simp only [hjm, Finset.prod_mul_distrib]
  rw [w778618, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end w439130.w633140
