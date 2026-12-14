module
public import P.M54826

public section

noncomputable section

namespace w439130.w611278

private lemma w725056 {g M : ℕ} {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (y : w935068 g M → L) (κ : ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (hθ : (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y)) :
    (⨆ c, ‖w667951 M τ' c‖) = ‖κ‖ * ⨆ c, ‖s (y c)‖ := by
  calc (⨆ c, ‖w667951 M τ' c‖) = ⨆ c, ‖w667951 M τ' (σ c)‖ := σ.iSup_comp.symm
    _ = ⨆ c, ‖κ‖ * ‖s (y c)‖ := by
      refine iSup_congr fun c => ?_
      have h := congrFun hθ c
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h
      rw [← norm_mul, ← h, norm_mul, hε, one_mul]
    _ = ‖κ‖ * ⨆ c, ‖s (y c)‖ := (Real.mul_iSup_of_nonneg (norm_nonneg κ) _).symm

theorem w448998 : w258057 := by
  intro g M L _ s τ' σ ε y a κ b₀ A ha hb₀ hε hθ hb hA w912463
  set Y := (τ'.map Complex.im).det with hY
  set S := ⨆ c, ‖s (y c)‖ with hS
  rw [w725056 s τ' σ ε y κ hε hθ] at hb
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun c => norm_nonneg _
  have w839747 : 0 ≤ ‖κ‖ * S := mul_nonneg (norm_nonneg _) hS0
  have w853981 : 0 < Y := by
    by_contra h
    rw [not_lt] at h
    have : (‖κ‖ * S) ^ 4 * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg w839747 4) h
    linarith
  have w410548 : 0 < ‖κ‖ * S := by
    rcases w839747.lt_or_eq with h | h
    · exact h
    · rw [← h] at hb
      norm_num at hb
      linarith
  have w871604 : 0 < S := lt_of_le_of_ne hS0 fun h => by
    rw [← h, mul_zero] at w410548
    exact lt_irrefl _ w410548
  have hsa : 0 < ‖s a‖ := norm_pos_iff.mpr ((map_ne_zero s).mpr ha)
  have hpi : 0 < (2 * Real.pi) ^ g := pow_pos (by positivity) g
  have w447083 : Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 ≤ A.toReal := by
    have h := ENNReal.toReal_mono hA w912463
    have hn : ‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖ =
        ‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g := by
      simp [norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos]
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal w853981.le, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_nnnorm, hn] at h
  have w437185 : 0 < ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 :=
    div_pos (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀) (pow_pos w871604 4)
  have hX : ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 ≤ A.toReal := by
    rw [div_le_iff₀ (pow_pos w871604 4)]
    calc ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀
        ≤ ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * ((‖κ‖ * S) ^ 4 * Y) := by gcongr
      _ = Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 * S ^ 4 := by ring
      _ ≤ A.toReal * S ^ 4 := by gcongr
  have w463900 := Real.log_le_log w437185 hX
  rw [Real.log_div (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀).ne'
      (pow_pos w871604 4).ne', Real.log_mul (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)).ne' hb₀.ne',
    Real.log_mul (pow_pos hsa 2).ne' (pow_pos hpi 2).ne'] at w463900
  rw [Real.log_mul hpi.ne' (Real.sqrt_pos.mpr hb₀).ne', Real.log_sqrt hb₀.le]
  simp only [Real.log_pow] at w463900 ⊢
  push_cast at w463900 ⊢
  linarith

end w439130.w611278
