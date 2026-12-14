module
public import P.M61903
public import P.M06297
public import P.M68269
public import P.M05036
public import P.M67055
public import P.M70022
public import P.M20516
public import P.M50900
public import P.M99268
public import P.M77647
public import P.M68699
public import P.M93296
public import P.M69143
public import P.M31783
public import P.M15405
public import P.M30244
public import P.M54984
public import P.M84241
public import P.M15763

@[expose] public section

namespace w387988

theorem w541070 : w524345 ∧ w459879 ∧ w050703 :=
  w422999 w939555 w593170
    w898149 w278046

theorem w051864 (hA : w358237)
    (w691566 : w057949) : w720196 :=
  w691566 w971090.1 w867372 w551002 hA

theorem w860300 (hA : w358237) (hU : w887481)
    (hP : w128735) : w664018 w768326 :=
  hP w971090.1 w867372 w551002 (hU hA w551002)
    (w658567 w551002) (w005210 w765405)
    w995845 w951724

theorem w510572 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (hL : w308025) (w395855 : w502032) (w060308 : w401601)
    (hE : w742634) : w403854 := fun K hK ↦
  hE K (hL K w971090.2.1 (w860300 hA hU hP)
      w541070.2.1 w541070.2.2 (hS K hK))
    (w060308 (w051864 hA w691566) w971090.2.1 w395855)

theorem w773296 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (hL : w308025) (w395855 : w502032) (w060308 : w401601)
    (hE : w742634) (hD : w785851) : w555887 :=
  fun K hK ↦ hD _ (w510572 hA w691566 hU hP hS hL w395855 w060308 hE K hK)

theorem w374990 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (w395855 : w502032) (hT : w818212)
    (hR : w760700) : w395510 := fun K hK ↦
  hR _ w186204 w240277
    (hT K w971090.2.2.2 (w051864 hA w691566)
      (w860300 hA hU hP) w541070.1 w541070.2.1
      w541070.2.2 (hS K hK) w395855)

theorem w339811 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (w395855 : w502032) (hT : w818212)
    (hR : w760700) (hC : w174989) :
    w023990 := fun K hK ↦
  hC _ w867372 (w374990 hA w691566 hU hP hS w395855 hT hR K hK)

theorem w777037 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (hL : w308025) (w395855 : w502032) (w060308 : w401601)
    (hE : w742634) (hT : w818212)
    (hR : w760700) (hC : w174989)
    (hI : w584978) : w412750 := fun K c hK hc ↦
  hI c (w531394 K) (w239225 K) hc
    (w510572 hA w691566 hU hP hS hL w395855 w060308 hE K hK)
    (w051864 hA w691566) w971090.2.2.1 w971090.2.1
    (w339811 hA w691566 hU hP hS w395855 hT hR hC K hK)

theorem w737824 (hA : w358237) (w691566 : w057949)
    (hU : w887481) (hP : w128735) (hS : w040871)
    (hL : w308025) (w395855 : w502032) (w060308 : w401601)
    (hE : w742634) (hSM : w857371)
    (hMin : w792127) : w915849 := fun K hK ↦
  hMin _ (w510572 hA w691566 hU hP hS hL w395855 w060308 hE K hK)
    (hSM w065003 w130068) w971090
    w966543

end w387988
