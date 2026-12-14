module
public import P.M63914

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701

theorem w816080.w625194 (sc : w816080) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.w654244
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.w694196 P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace w169977

theorem w077896.mono {L : w169977} {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.w077896 c' sc g t G₀ e₀ ε₀) : L.w077896 c sc g t G₀ e₀ ε₀ := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w462571 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  obtain ⟨⟨he, hτ⟩, hK, w354342, hβ, hlo, hΛ, hfl, w223238, hY⟩ := h.w654594
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have w813904 : 1 ≤ g.β * sc.T := by nlinarith
  have w420389 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) w462571
  refine { h with
    w654594 := ⟨⟨le_trans he hinv, hτ⟩, hK, w354342, le_trans w462571 hβ, le_trans w420389 hlo, le_trans w420389 hΛ, hfl,
      ?_, hY⟩
    w990192 := le_trans w462571 h.w990192
    w627466 := le_trans (mul_le_mul_of_nonneg_left w420389 (pow_nonneg sc.w625194 _)) h.w627466 }
  intro P hP
  obtain ⟨h1, h2⟩ := w223238 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end w169977
end w883580
