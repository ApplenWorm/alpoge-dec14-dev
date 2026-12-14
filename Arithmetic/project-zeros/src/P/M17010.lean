import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w509666 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ Units.torsionOrder K := by
  have : NeZero n := ⟨hn.ne'⟩
  exact NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ

end

end v648205.w538264.w107924
