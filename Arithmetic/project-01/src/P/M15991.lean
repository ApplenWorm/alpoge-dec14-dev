import P.M52092

namespace w595962

open w807688

theorem w741503 {β : ℕ → ℕ} (frames : w506796) (h : w116828 β) : v665085 β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.w575774 hχ hE (Nat.factorial_ne_zero _) inv

end w595962
