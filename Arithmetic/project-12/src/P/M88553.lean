module

public import P.M56139
import P.M95647
import P.M45841

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v887503
variable {L : Type*} [Lattice L] [w529494 L]
theorem v257266 : v767560 (v887503 L) where
  toCompleteSpace := w803861.w748750
  w323410 F G := by
    obtain ⟨M, -, cn⟩ := w803861.w555670 F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : v767560 (v887503 L) := v257266
theorem w698889 (F G : v887503 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => w529494.shift (τ * s) F.pt ⊓ w529494.shift (-(1 - τ) * s) G.pt)
    (v767560.w281695 F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := w803861.w555670 F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← v767560.w626702 h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem w436199 (F G : v887503 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (v767560.w281695 F G τ).w907786 = (1 - τ) * F.w907786 + τ * G.w907786 := by
  by_contra ne
  set M := v767560.w281695 F G τ
  set e := (1 - τ) * F.w907786 + τ * G.w907786 - M.w907786 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := v767560.w773463 F G (F.shift s) h
    rw [w267539, w267539, w267539, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem w456682 {c : ℝ} (ne : ∃ F : v887503 L, F.w907786 = c) : v767560.w248633 {F : v887503 L | F.w907786 = c} where
  closed := isClosed_eq w383946 continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [w436199 F G h, hF, hG]; ring
  ne := ne
end v887503

end w357961
