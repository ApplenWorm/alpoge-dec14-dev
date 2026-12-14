import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open IntermediateField
open scoped NNReal

namespace w124953

theorem w628165 {x : ℝ≥0} (h : w553964 x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold w553964 at h
  linarith

theorem w005206 {x : ℝ≥0} (h : w553964 x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold w553964 at h
  linarith

theorem w012748 (x : ℝ≥0) : w553964 x⁻¹ = -w553964 x := by
  simp [w553964, Real.log_inv]

theorem w365006 (cl : w325526) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : v696127 L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.w661467 L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.w890302 L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem v179990 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : w267866 L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end w124953

open w124953 in
theorem w017162 : w339405 := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, w718289, hdt⟩ := w365006 cl ht
  refine ⟨d, w718289, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := w628165 hinf
    have w846707 : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have w575570 : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have w712357 : w553964 (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, w012748, hinf]
      norm_num
    obtain ⟨w463900, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [w718289]⟩)
      (inv_ne_zero w846707) hbu (by rw [w575570])
    refine ⟨-t, w463900, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [w718289]) w575570 c hc
      refine ⟨ρ, by rw [h1, w712357, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (v179990 b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := w005206 hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, w553964] at hc₀
    have w575570 : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, w718289, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨w463900, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [w718289]⟩) hu0 hbu (by rw [w575570])
    refine ⟨t - algebraMap L Ω c₀, w463900, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [w718289]) w575570 c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (v179990 b c₀)
      exact absurd (w628165 hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have w713276 : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ w713276]; exact hbu), b.2.1 _ w713276] at hc
        simp [w553964] at hc

end w439130.w902588.v581810
