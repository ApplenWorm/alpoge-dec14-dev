import Mathlib
import P.M90007
import P.M57542

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

namespace X

lemma w090872 {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : w316019 v M = v282432 v M := rfl

lemma w355891 (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma w098352 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (w488808 v r) ≤ 2 * v568754.w630835 v r := by
  by_cases w573381 : IsNonarchimedean ⇑v
  · simp [w488808, v568754.w630835, w573381]
  · have h1 : w488808 v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [w488808, w573381]
    have h2 : v568754.w630835 v r = 2 * r * Real.log r := by simp [v568754.w630835, w573381]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := w355891 r
      linarith

theorem w205506 : v568754.w778853 := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, w557112, hle⟩ := w018216.w778853 v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, w557112, hle⟩

theorem w331135 : v568754.w468464 := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT w247499 w626475 ha hla w771293
  have h := w492217 v M M' S T la la' a a' hM hM' hT w247499 w626475 ha hla w771293
  have hk := w098352 v r
  rw [w090872, w090872]
  linarith

theorem w173037 : v568754.w441309 := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := w018216.w441309 M hM
  have hl := w355891 r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [w090872]
    linarith
  · have h := h2 v
    rw [w090872]
    linarith

theorem w552731 : v568754.w803503 := by
  intro L w300491 ι _ _ V V' g Z Z' w528567 hg w518767
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := w018216.w803503 V V' g Z Z' w528567 hg w518767
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla w771293 => ?_⟩
  have h := H v s t a a' hst ht ha hla w771293
  have hk := w098352 v (v857391 V Z)
  rw [w090872, w090872]
  linarith

end X

end w018216
