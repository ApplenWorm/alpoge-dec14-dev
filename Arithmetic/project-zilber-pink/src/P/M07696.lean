import P.M11610

set_option autoImplicit false
namespace w490478
open w228282

def w291515 : Prop := w506229 v783589
def w632332 : Prop := w631412 ∧ w191911
theorem w887455 (s : w296086) (w275343 : w160539) (ind : w226838) (w685956 : w479949) (w109273 : v542856.w254435) (a : w291515) : w632332 :=
  have z := w275343 _ s (ind _ s a)
  ⟨w685956 z, w109273 z⟩
end w490478
