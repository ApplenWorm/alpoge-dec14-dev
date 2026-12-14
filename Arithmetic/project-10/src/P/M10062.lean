module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def w857838 (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem w500598 (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : w594332)
    (h : w727919 W κ) : w727919 (w857838 w • W) κ := by
  have hd : w416330 (w857838 w • W) = (w : ℤ_[p]) ^ 12 * w416330 W := by
    simp only [w416330, w857838, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (w857838 w • W).a₄ ^ 2 - 4 * (w857838 w • W).a₂ * (w857838 w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [w857838, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [w727919, w022120, w233671, w213565, w195938,
    w857838, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem w777810 (hT : w304563)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : w594332} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : w727919 W κ) (hW' : w727919 W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with w573381
  have w889214 : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with w641503
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have w886503 : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, w641503, w889214, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have w829005 : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral w886503 w829005
  obtain ⟨s, hs⟩ := s_integral_of_u_integral w886503 w829005
  obtain ⟨t, ht⟩ := t_integral_of_u_integral w886503 w829005
  have w734784 : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine w886503.symm.trans ?_
    congr 1
    ext
    · rw [← w829005]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have w351038 : w411796 W W'' := ⟨r, s, t, w734784⟩
  have w221372 : W.Δ = W''.Δ := by simp [w734784, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ w351038 hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [w641503]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have w890153 : W'' = w857838 w • W' := by
      ext <;> simp [w857838, w641503, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ w351038 hW).1 κ' (w890153 ▸ w500598 W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [w221372, w890153, variableChange_Δ]
    simp only [w857838, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem w930415 : w017266 := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with w134881
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact w777810 hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := w777810 hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end w387988.w007212
