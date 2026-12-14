module
public import P.M56867
public import P.M84803

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 w439130.V.v992012.w451509 w069801

theorem w499585 (all : w625715) (lang : w364185) : w324111 := by
  intro A hA G' hG'
  have weak : w704523 (w126701^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.w375972 0 8 b
  have sections : w805659.w797880 (w126701^[9] A) :=
    w029522 _ _ (w607447 hA.1 8 fun _ => le_rfl) weak.w505422.1 weak.w505422.2.2.2.2.2.2.2.1
      weak.w616154
  have w342749 : w622430 (w126701^[9] A) (w126701^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (w607447 hA.1 9 hG') sections w342749

end w439130.v262029.w374723.w410618
