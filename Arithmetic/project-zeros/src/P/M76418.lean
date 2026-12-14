module

public import P.M78906
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w202097

open w920300.w771498

theorem w726423 {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (w189047.w225257 f).v364617 m 0 (w355499 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · intro a b hab
    simp only [w189047.w225257]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [w189047.w225257]
    split_ifs <;> simp
  · simp only [w189047.w225257]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have w715245 : f k ≠ 0 := by
      intro h0
      apply w713276
      simp [w189047.w225257, h0]
    obtain ⟨w532320, w578897⟩ := hw k w715245
    refine ⟨w532320, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact w578897
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold w355499
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end w920300.v599355.w134335.w202097
