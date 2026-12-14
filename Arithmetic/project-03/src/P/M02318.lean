import P.M67761
import P.M92281
import P.M15926
import P.M24285

namespace w595962

open w439130.w611278.w960567

theorem w957820 : (w980309 w519040 ∧ w755114 w184670 ∧
      w205661 w543411 w965672) ∧
    (Computable w519040 ∧ (Computable fun x : ℕ × ℕ × ℕ => w184670 x.1 x.2.1 x.2.2) ∧
      Computable w543411 ∧ Computable₂ w965672) ∧
    ∀ r, 5 ≤ r → (∀ g, w519040 g ≤ ack r (g + 5)) ∧ (∀ g N k, w184670 g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, w543411 g ≤ ack r (g + 5)) ∧ ∀ g M, w965672 g M ≤ ack r (g + M + 5) :=
  ⟨⟨w118216, w706225, w380316⟩, w866614,
    fun _ => w090769⟩

end w595962
