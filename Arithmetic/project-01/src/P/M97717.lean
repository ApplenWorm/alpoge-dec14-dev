import P.M99354
import P.M52179

namespace w675311.w776185
open w341306.w776185

theorem w392950 : w804453 → w146681 := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := w457163.v044035 gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end w675311.w776185
