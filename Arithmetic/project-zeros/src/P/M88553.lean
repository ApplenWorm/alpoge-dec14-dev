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
theorem v257266 : v767560 (v887503 L) := by
  refine { toCompleteSpace := w803861.w748750, w323410 := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := w803861.w555670 F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : v767560 (v887503 L) := v257266

private theorem w465178 {F G M : v887503 L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = v767560.w281695 F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply v767560.w626702 hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem w698889 (F G : v887503 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => w529494.shift (τ * s) F.pt ⊓ w529494.shift (-(1 - τ) * s) G.pt)
    (v767560.w281695 F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := w803861.w555670 F G h
  rwa [← w465178 h hM]
theorem w436199 (F G : v887503 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (v767560.w281695 F G τ).w907786 = (1 - τ) * F.w907786 + τ * G.w907786 := by
  set M := v767560.w281695 F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact v767560.w525881 F G h
  have hG : dist M G = (1 - τ) * dist F G := v767560.w038080 F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.w907786 - ((1 - τ) * F.w907786 + τ * G.w907786)) := fun s => by
    have c := v767560.w773463 F G (M.shift s) h
    rw [w267539, w267539, w267539, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem w456682 {c : ℝ} (ne : ∃ F : v887503 L, F.w907786 = c) :
    v767560.w248633 {F : v887503 L | F.w907786 = c} := by
  refine ⟨isClosed_eq w383946 continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [w436199 F G ht, hF, hG]
  ring
end v887503

end w357961
