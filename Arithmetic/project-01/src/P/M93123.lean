module
public import P.M28601

@[expose] public section

namespace w439130.v262029.w988133.v645707.w049159

theorem w182996 (w727006 : w249130) (remainder : w640362) (roots : w312484) (encoding : w574387)
    (spanning : w610049) (w183261 : w046962) (integral : w006556)
    (clause : w877420) (witness : w414439) (w819945 : w566605) (valid : w387253) :
    w439130.V.v817492.w790324 := fun a G G' h =>
  ⟨witness w727006 encoding spanning (clause w727006 (roots remainder) w183261 integral) a G G' h,
    valid (roots remainder) w819945 a G G' h⟩

end w439130.v262029.w988133.v645707.w049159
