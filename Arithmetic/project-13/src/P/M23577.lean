import P.M74154
import P.M55066

namespace w439130.w906888.v033979
open w357961 NumberField

def w175935 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (s : w560388.w816080)
    (m : ℕ) (J : ℝ),
  E.w541061.v724991 T s m → w184612 T → v538031 (w397788 T.n) (w700570 T.n m) F ≤ J →
    w561528 F T s m (w700570 T.n m) J

end w439130.w906888.v033979
