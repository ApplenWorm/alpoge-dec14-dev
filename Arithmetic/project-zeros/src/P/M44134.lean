module
public import P.M24752

@[expose] public section

noncomputable section

namespace w920300.v359527.w134787.w377994

open w883580

theorem w722368 (sc : w816080) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  exact h7.trans (sc.w694196 P hP).2

theorem w451129 {c c' : ℕ} {sc : w816080} {g : w566519} (hcc : c ≤ c') (h : w386538 c' sc g sc.T) :
    w386538 c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w236722 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have w462571 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have w874779 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have w860464 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ w860464 hcc
  refine ⟨h1, h2, w236722.trans h3, w462571.trans h4, w462571.trans h5, w911673, ?_, w376869⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos w404670 c) w236722
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem w323783 {c c' : ℕ} {sc : w816080} {g : w566519} (hcc : c ≤ c') (h : w111917 c' sc g) : w111917 c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos w404670 c) (pow_le_pow_right₀ hT hcc)), hβ⟩, w451129 hcc hw⟩

end w920300.v359527.w134787.w377994
