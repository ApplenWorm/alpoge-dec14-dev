import P.M90806
import P.M06266
import P.M30844

theorem w399838.J.w444202 {F : J.Sc} {S : w581521.w911996} (g : w265480 F) (h : M.w248785 F S) : X.w248785 F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.v124077 g R), c.2⟩
