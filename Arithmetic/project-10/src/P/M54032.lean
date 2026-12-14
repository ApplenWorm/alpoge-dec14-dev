module
public import P.M17286
public import P.M21972
public import P.M10162
public import P.M29441

@[expose] public section

namespace w387988

open w351061 Real CongruenceSubgroup

private lemma w012696 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : w707298 ε K T ≤ w707298 ε K N := by
  unfold w707298
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma w827968 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ w707298 ε K T := by
  unfold w707298
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma w635175 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (w665134 : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * w707298 ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * w707298 ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have w132161 : (T : ℝ) ≤ N := by exact_mod_cast w665134
  have w463900 : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) w132161
  have w154330 : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := w012696 hε hε' hK w132161
  have hs0 := w827968 (ε := ε) hK T
  gcongr

theorem w569688 : w860299 := by
  intro w577631 w683739 w325430 ε K hε hε' hK w188020 W hΔ w159613 N hN
  obtain ⟨L, M, f, c, D, hW, w463283, hc, hP, hD, w348618⟩ :=
    w885313 w325430 ε K hε hε' hK w188020 W hΔ w159613
  obtain ⟨hN1, w665134⟩ := w577631 W hΔ w159613
  have w690640 := w683739 W hΔ w159613
  rw [← hN] at hN1 w665134 w690640
  have hE : w352087 W (W.baseChange ℚ).LFunction := w943547 W hΔ w159613
  have w171548 : w445573 W ∣ M := w808693 W M f _ hΔ hE hW.2.2.2.2
  have w857782 : 1 ≤ w445573 W := Nat.pos_of_dvd_of_pos w665134 hN1
  exact ⟨L, M, f, c, D, hW, w463283.trans (mul_dvd_mul_left 1728 w665134),
    w690640.trans (mul_dvd_mul_left 1728 w171548), hc, hP, hD,
    w348618.trans (w635175 hε hε' hK w857782 (Nat.le_of_dvd hN1 w665134))⟩
end w387988
