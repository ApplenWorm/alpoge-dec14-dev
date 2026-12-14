import P.M74569

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w713601 {x : mixedSpace F} {ε : ℝ} {I : FractionalIdeal (𝓞 F)⁰ F} (hε : 0 < ε)
    (h : w947289 x ε I) {a b : F} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 6 / (√|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)) ^ (finrank ℚ F : ℝ)⁻¹ * ‖w381272 F x
        ε (a, b)‖ := by
  have hI : I ≠ 0 := by
    rintro rfl
    rcases hab with h0 | h0
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 ha)
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 hb)
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm I : ℚ) := by
    have h1 : (FractionalIdeal.absNorm I : ℚ) ≠ 0 :=
        fun h0 => hI (FractionalIdeal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h1)
  have hD : (0 : ℝ) < √|(discr F : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero F))
  set s := √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) with w333378
  have hs : 0 < s := mul_pos hD hN
  obtain ⟨w, hw⟩ := h a ha b hb hab
  set M := max (ε * w a) (mixedEmbedding.normAtPlace w
      (mixedEmbedding F b + x * mixedEmbedding F a) / ε)
  have hM : M ≤ ‖w381272 F x ε (a, b)‖ := w439737 x hε a b w
  have w646646 : 0 ≤ M := le_max_of_le_left (mul_nonneg hε.le (apply_nonneg _ _))
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have w432456 : s ^ (finrank ℚ F : ℝ)⁻¹ ≤ 6 * M := by
    calc s ^ (finrank ℚ F : ℝ)⁻¹ ≤ ((6 * M) ^ finrank ℚ F) ^ (finrank ℚ F : ℝ)⁻¹ :=
          Real.rpow_le_rpow hs.le hw (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 6 * M := Real.pow_rpow_inv_natCast (by positivity) hd
  have hpos : 0 < s ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_pos_of_pos hs _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  linarith

end w439130.w906888
