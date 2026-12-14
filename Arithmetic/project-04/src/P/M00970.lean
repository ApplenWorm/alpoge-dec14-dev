import P.M98322
import P.M35822
import P.M44240
import P.M22560
import P.M94221
import P.M29032

namespace w439130.w772194.v795747

theorem w776373 : w887297 := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have w080584 : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := v519249.w304965 C.field T₁ w080584
  have han : ∀ (y : v506607 N) (c : v506607 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => w583990.w798399 C.field T₁ ρ X hX y c hy hc
  obtain ⟨w332889, w197245⟩ := w197504.w014222 C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : v506607 N × v506607 C.R → v506607 N := fun p l => X p l one with hE
  have w079989 : ∀ (y : v506607 N) (c : v506607 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have w076856 : E (y, 0) = y := w332889 y hy₁
  refine ⟨w076856, fun c => ?_, fun c hc => ?_⟩
  · have h1 := w197245 y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((w079989 y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : v506607 N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => v279246 C.field z c) (by simpa using w076856)
  · have w549761 : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (v279246 C.field (E (y, t • c)) c) t := by
      intro t ht
      have w147913 : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul w147913.le w549761 (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact w197245 y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using w076856
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨w079989 y c hy₁ hc', fun w167635 => ?_, fun w660186 => ?_⟩
    · have := w987984.w184372 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact w167635)
      rwa [hg1] at this
    · have := w987984.w714591 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact w660186)
      rwa [hg1] at this

end w439130.w772194.v795747
