import P.M98608
import P.M32347
import P.M96190
import P.M72936
import P.M32229
import P.M67515
import P.M76701

namespace w595962

open w807688

theorem w411605.w638277 {β : ℕ → ℕ} (h : w411605 β) (hβ : Computable β) :
    w429499 β :=
  w912114 hβ w700985 w842965 (w741503 w700985 (h.w019748 hβ))
    (w936717 hβ (h.w350224 hβ)) w719430 w788670 w348252

theorem w183975 [Primcodable w340002] (field : w196296) (search : w979083)
    (h : w313156.v878938 ∨ w439130.w611278.w566884) (b : ℕ) : w162278 fun _ => b :=
  have ⟨_, _, h, level⟩ := w792528 h
  w993157 field (.const b) (w828499 w719430)
    ((w301603 h level b).w638277 (.const b)) search

theorem w446617 (search : w979083) : w910376 :=
  ⟨w826213, fun field => ⟨fun h => w183975 field search (.inl h), fun h =>
    w993157 field .id (w828499 w719430) ((w090409 h).w638277 .id) search⟩⟩

end w595962
