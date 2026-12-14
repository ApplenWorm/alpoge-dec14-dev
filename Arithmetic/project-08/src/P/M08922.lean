module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open Real

namespace w815377

theorem w763262 (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ v563462 d h p := by
  unfold v563462
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end w815377

theorem w186027 : w815377 := by
  intro p d h _ hh hlt
  have w376869 := w815377.w763262 d p (h := h) hh
  have h2 : (2 : ℝ) ≤ v563462 d h p := le_trans (by norm_num) w376869
  have w462571 : v563462 d h p ≤ v563462 d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end w387988.w875162.w287950
