import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w651483 : v018682 := by
  intro w q c t m hq hc ht
  have hx : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ + q := fun k => by positivity
  have key : ∀ k : ℕ,
      ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t)))
        = ‖w‖ₑ ^ 2 * (ENNReal.ofReal (((k : ℝ) + 1)⁻¹ + q) ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹) := by
    intro k
    have e : Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))
        = (((k : ℝ) + 1)⁻¹ + q) ^ (-c) * (t ^ m)⁻¹ := by
      rw [Real.rpow_def_of_pos (hx k), neg_add, Real.exp_add, ← Real.rpow_natCast,
        Real.rpow_def_of_pos ht, ← Real.exp_neg]
      congr 1 <;> congr 1 <;> ring
    rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_rpow_of_pos (hx k),
      ENNReal.ofReal_inv_of_pos (by positivity)]
  simp_rw [key]
  rw [← ENNReal.mul_iSup, ← ENNReal.iSup_mul]
  congr 2
  apply iSup_eq_of_tendsto
  · intro i j hij
    simp only
    rw [ENNReal.ofReal_rpow_of_pos (hx i), ENNReal.ofReal_rpow_of_pos (hx j)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_nonpos (hx j) _ (neg_nonpos.2 hc)
    have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    gcongr
  · have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ + q) Filter.atTop (nhds (0 + q)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const q
      simpa [one_div] using this
    rw [zero_add] at h0
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp h0)

end w439130.w705092.v651840
