import P.M59207
import P.M77071
import P.M97746

set_option autoImplicit false
namespace w399838.v683949
open w581521 J
theorem w530337 {F : ℕ → ℕ} {S : w911996} (ty : w209888.w101737) (el : w209888.w220970) (w110666 : E.w416950) (w485162 : w581521.F.w814132) (w109143 : w810138.F.w781405) (cn : w964983.w731612) (ul : w209888.w782148)
    (w357546 : w209888.w399240) (fr : w021657) (g : w265480 F) (w670006 : J.w135023 F) (w833574 : w943318 F) (ws : X.w930344 F S) : w443455 (w733626 (w733626 F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := v537254 ty el w110666 w485162 w109143 cn ul w357546 fr g w670006 c.w570199 (w833574 D R _ (w040329 c) le_rfl).1 (w833574 D' R _ (w040329 c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((v124077 g R).trans a)) b d).w456816
  exact ⟨n, l.trans ((w318681 g R 2 99).trans (w671028 (w308532 g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (v124077 g R'))).up
    (((w308532 g).mono (w671028 g R')).trans (w318681 (w308532 g) R' 2 99))⟩
end w399838.v683949
