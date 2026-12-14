import P.M31581
import P.M27434

set_option autoImplicit false
namespace w399838.w424436.w775392
variable {F G : Sc}
theorem v424999 (h : w961495 F G) (lin : w013658 F) (w833695 : w744042 F) : w785210 G := w813715 h.1 h.2 lin w833695
theorem w524655 (aut : w810138.F.w781405) (h : w961495 F G) (lin : w013658 F) (w520274 : w121271 F) (tor : w804198 F) : w763747 G :=
  w082964 aut h.1 h.2 lin (fun R n M l x b c => (w520274 R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end w399838.w424436.w775392
