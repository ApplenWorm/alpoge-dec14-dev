import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M62525

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem v309861 {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := v648205.w507089.v043024.w828331
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := v648205.w507089.v043024.w210180
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := v648205.w507089.v043024.w210180
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end v648205.w538264.w107924
