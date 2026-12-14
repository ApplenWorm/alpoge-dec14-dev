import P.M04725
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)
section gen
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K}
end gen
section w689536
variable {l : ℕ} [Fact l.Prime]
end w689536
section w883369
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w883369
section w390667
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w390667
section w071647
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w071647
section w433149
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w433149
theorem w658289 [w399838.T.Sc] (hG : w581521.w608183.T.w681509) : w581521.w608183.T.w792789 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * w661683 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : w485211 L l β w661683 c := w868705 n L ℚ_[l] (w972854 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := w052588 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * w661683 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * w661683 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * w661683 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * w661683 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := w158995 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact w456729 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', w762555 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact w762555 (w444823 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end w581521.w608183
