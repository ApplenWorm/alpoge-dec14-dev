import P.M49207

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem w258517 (h : finrank ℚ F = 1) (a : 𝓞 F) : ∃ c : ℤ, (c : 𝓞 F) = a := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have : Subsingleton (Fin (finrank ℚ F)) := by rw [h]; infer_instance
  let k : Fin (finrank ℚ F) := ⟨0, by omega⟩
  refine ⟨ω.repr (a * ω k) k, ?_⟩
  have hs := ω.sum_repr (a * ω k)
  rw [Fintype.sum_subsingleton _ k] at hs
  have h0 : ((ω.repr (a * ω k) k : ℤ) : 𝓞 F) * ω k = a * ω k := by rw [← zsmul_eq_mul]; exact hs
  exact mul_right_cancel₀ (ω.ne_zero k) h0

theorem w578462 (h : finrank ℚ F = 1) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), w814285 e := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  refine ⟨ω.prod ω, fun a i j => ?_⟩
  obtain ⟨c, rfl⟩ := w258517 h a
  have w239453 : ((c : 𝓞 F)) • (ω.prod ω) j = c • (ω.prod ω) j := Int.cast_smul_eq_zsmul (𝓞 F) c _
  rw [w239453, map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
  have hl : Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) = Real.exp 8 := by
    rw [h, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one]
  rw [hl]
  have hc : house (((c : 𝓞 F) : F)) = |(c : ℝ)| := by
    have : (((c : 𝓞 F)) : F) = (c : F) := rfl
    rw [this, house_intCast, Int.cast_abs]
  rw [hc]
  have he : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have ha : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  split_ifs
  · simp only [smul_eq_mul, mul_one]
    nlinarith
  · simp only [smul_eq_mul, mul_zero, Int.cast_zero, abs_zero]
    positivity

end w439130.w906888
