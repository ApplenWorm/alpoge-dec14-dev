module
public import P.M92472
public import P.M75014

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

theorem w608390 {K : ℕ → ℕ} (hK : w320756 K)
    (w544542 : w418395) (w005204 : w824480) (w561748 : w030325)
    (w765761 : w229696)
    (w830589 : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → w825055 p n →
      ¬ p ^ 2 ∣ Nat.fib (w467014 p))
    (h₁ : w775613) (h₂ : w751922)
    (h₃ : w413266) :
    w464494 10 (w266310 (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := w988153 (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ w544542 _ hB) w005204 w561748 w765761) w830589 w765761

end w439130.w409989.w451509
