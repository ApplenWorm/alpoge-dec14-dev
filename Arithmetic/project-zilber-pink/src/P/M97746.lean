import P.M06210

namespace w399838.J
def w261240 (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem w839076 : w196953 7 0 w261240 := fun _ _ l R => (w925203 7 R).trans (l R)
def w135023 (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem w670006 : w196953 8 0 w135023 := fun _ _ l R => (w925203 8 R).trans (l R)
def w290916 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem w085402 : w196953 9 0 w290916 := fun _ _ l R => (w925203 9 R).trans (l R)
def w122305 (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem w136445 : w196953 10 0 w122305 := fun _ _ l R => (w925203 10 R).trans (l R)
end w399838.J
