import P.M35625

namespace w439130.w705092.v746865
open w772194

def w086014 : Prop := v795747.w941595 → w690596
def w262201 : Prop := w390787 → w690398
def w101337 : Prop := w365929 → w857359 → w690596 → w390787 → w690398 → w339065 → w572412
def w171228 : Prop := w857359 → w390787 → w265376 → w198344
def w277221 : Prop := w857359 → v897773
def w859518 : Prop := w823593 → w009306 → w823491
def w219627 : Prop := w009306 → w823491 → w210526
def w334959 : Prop := w878916 → w009306 → w546228
def w924663 : Prop := w069227 → w956144 → w009306 → w572506
def w076575 : Prop := v602443 → w041309 → w009306 → w823491 → w210526 → w546228 → w572506 →
  w555688
def w495517 : Prop := v897773 → w348891 → w299670
def w036368 : Prop := v602443 → w677248 → v717034
def w746768 : Prop := w884547 → w677248 → w348891 → w299670 → w023189 → w839961 →
  v717034 → w512201
def w652500 : Prop := v602443 → w586472 → w512201 → w920481 → w343400
def w059921 : Prop := w857359 → w572412 → w198344 → w524132 → w999350 → w555688 → v717034 → w512201 →
  w920481 → w343400 → v240081 → v204334 → w473788

structure v864631 : Prop where
  w514618 : v795747.w941595
  w265628 : w365929
  cover : w041309
  w364208 : w823593
  bounded : w878916
  w127987 : w069227
  w635197 : w956144

theorem w255910 (h : v864631) (w107538 : w857359) (model : w086014) (away : w390787)
    (w946033 : w262201) (w978141 : w339065) (atlas : w101337) (two : w265376) (glue : w171228)
    (presentation : w277221) (w641148 : w524132) (frame : w999350) (points : w009306) (cover : w859518)
    (w218442 : w219627) (w483221 : w334959) (w833226 : w924663) (w207695 : w076575)
    (space : w348891) (inverse : w495517) (finite : w023189) (extend : w839961)
    (projection : w036368) (w150829 : w746768) (w719954 : w920481) (form : w652500)
    (w382262 : w059921) (connected : w884547) (common : w677248) (comb : w586472)
    (canonical : v240081) (w727006 : v602443) (positive : v204334) : w473788 :=
  have hc := cover h.w364208 points
  have hp := projection w727006 common
  have hd := w150829 connected common space (inverse (presentation w107538) space) finite extend hp
  w382262 w107538 (atlas h.w265628 w107538 (model h.w514618) away (w946033 away) w978141) (glue w107538 away two) w641148 frame
    (w207695 w727006 h.cover points hc (w218442 points hc) (w483221 h.bounded points)
      (w833226 h.w127987 h.w635197 points)) hp hd w719954 (form w727006 comb hd w719954) canonical positive

end w439130.w705092.v746865
