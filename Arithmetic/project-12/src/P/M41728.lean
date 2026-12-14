import P.M79687
import P.M23309
import P.M44652
import P.M35199
import P.M85888

namespace w439130.E.v798222
open w439130.v896959

def w982539 : Prop :=
  w704038 → w605462 → ∀ (s : ℕ) (w187845 kf : ℕ → ℕ), Computable w187845 → Computable kf →
    Computable₂ fun d t => w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))

def w145509 : Prop :=
  w704038 → w605462 → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => w466947 cF d t (J d t) (Q d t)

def w367349 : Prop := w704038 → w605462 → Computable w949398

def w460349 : Prop := w704038 → w605462 → Computable w949381.w468242

def w881873 : Prop := w704038 → w605462 → Computable₂ w439130.F.w288696

end w439130.E.v798222
