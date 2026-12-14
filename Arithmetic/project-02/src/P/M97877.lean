import P.M80652
import P.M69476

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

theorem w761875 (hG : w223670) (hF : w443776) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : w060579 A γ) (hB : w060579 B γ') (hk : 0 < k) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : w184541 k φ D) (hD' : w184541 k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, w619306⟩ := hD
  obtain ⟨b', c', hb', hc', w932299⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.w227578 fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have w724196 : C c * D = C c' * D' * M.det ^ 2 := w640262 <| by
    filter_upwards [w619306, w932299, w764141 hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, w099466 (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have w557112 : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [w724196, h])
  have hl := leadingCoeff_ne_zero.2 w557112
  have w639332 : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff w724196
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.w158975 hM w557112 (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv w557112, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [w724196, w639332, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ w557112]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).v633342 hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((w932788 hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, w219833] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end w439130.w705092.w742786
