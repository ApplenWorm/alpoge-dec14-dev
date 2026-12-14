import P.M33989
import P.M76646
import P.M63292

set_option autoImplicit false
namespace w258468.w042239.W
open w258468.W w258468.w232366
theorem w002370 (s : ℕ) : v337716 s s s ≤ E (100 ^ 1) s := by
  unfold v337716
  exact w488775.mono (j := 14) (.add (.mul (.add (.mul .v570375 (.add (.add (.mul (.mul .v570375 .v570375) (.mul (.mul .v952775 .v570375) .v570375))
    (.mul (.v639272 (.mul (.mul .v570375 (.mul .v570375 (.add .v570375 .v570375))) .v570375)) .v570375)) (.mul .v570375 .v570375))) (.mul .v570375 (.mul .v570375 (.add .v570375 .v570375)))) .v570375) (.mul (.v639272 .v570375) .v570375))
theorem w413370 (w676138 : w803620.w846000) (w269440 : w803620.w866873) (eta : w803620.w584885) : w258468.W.w989175 := by
  refine ⟨fun s => v337716 s s s, w002370, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := w803620.w719281.w136743 w676138 w269440 f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => w081544 _ a b (h g u)⟩
end w258468.w042239.W
