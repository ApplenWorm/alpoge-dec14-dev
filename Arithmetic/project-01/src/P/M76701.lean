import P.M92148
import P.M27037
import P.M84162

namespace w595962

theorem w411605.w422111 {β : ℕ → ℕ} (h : w411605 β) (hβ : Computable β) : w816734 β :=
  w265275 hβ w700985 w842965 (w741503 w700985 (h.w019748 hβ))
    (w936717 hβ (h.w350224 hβ))

theorem w655767 (h : w313156.v878938 ∨ w439130.w611278.w566884) (b : ℕ) : w816734 fun _ => b :=
  have ⟨_, _, h, level⟩ := w792528 h
  (w301603 h level b).w422111 (.const b)

theorem w327110 : w237076 :=
  ⟨fun h => w655767 (.inl h), fun h => (w090409 h).w422111 .id,
    fun _ _ _ _ c c' _ h => w297701 c c' h⟩

end w595962
