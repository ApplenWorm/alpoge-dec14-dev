module
public import P.M44073
public import P.M75699
public import P.M31966
public import P.M28203
public import P.M37077
public import P.M02321
public import P.M14037
public import P.M83927
public import P.M09842

@[expose] public section

namespace w387988

open w351061

private theorem w753834 (w335322 : w524914)
    (w395855 : w275090) (w079452 : w309048) (w007137 : w716368)
    (w552858 : w340536) (w061334 : w686319) (hU : v419420) :
    w784775 ∧ w539451 :=
  w061334 fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, w552858 d ε A hε hε' hA (w395855 w335322) w079452 w007137⟩

private theorem w362451 (w335322 : w524914)
    (w395855 : w275090) (w079452 : w309048) (w007137 : w716368)
    (w552858 : w782516) (w061334 : w073408) (hU : w162257) :
    w854634 ∧ w813913 :=
  w061334 fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, w552858 d ε C hε hε' hC (w395855 w335322) w079452 w007137⟩

theorem w594926 : w087820 := fun hU ↦
  (w753834 w806936 w143223
    w742034 w926989 w369344 w979510 hU).1

theorem w598274 : w269799 := fun hU ↦
  (w753834 w806936 w143223
    w742034 w926989 w369344 w979510 hU).2

theorem w171336 : w099514 := fun hU ↦
  (w362451 w806936 w143223
    w742034 w926989 w075873 w693173
    hU).1

theorem w795670 : w318876 := fun hU ↦
  (w362451 w806936 w143223
    w742034 w926989 w075873 w693173
    hU).2

end w387988
