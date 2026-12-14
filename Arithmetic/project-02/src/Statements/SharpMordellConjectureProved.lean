import Statements.SharpMordellConjectureDefinitions
import P.M90027
import P.M81726
import P.M12030
import P.M98984

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace w256726

theorem w118672 : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.w439130.w285463.w215705) ∧
      (type_of% @_root_.w439130.w285463.w188566)) ∧
    ((type_of% @_root_.w439130.w285463.w074223) ∧
      (type_of% @_root_.w439130.w285463.w328907) ∧
      (type_of% @_root_.w439130.w285463.w318829)) ∧
    ((type_of% @_root_.w439130.w285463.v452909) ∧
      (type_of% @_root_.w439130.w285463.w932023) ∧
      (type_of% @_root_.w439130.w285463.w039976) ∧
      (type_of% @_root_.w439130.w285463.w137915)) ∧
    ((type_of% @_root_.w439130.w285463.w098485) ∧
      (type_of% @_root_.w439130.w285463.w755491) ∧
      (type_of% @_root_.w439130.w285463.w397653) ∧
      (type_of% @_root_.w439130.w285463.w871127)) ∧
    ((type_of% @_root_.w439130.w285463.w639321) ∧
      (type_of% @_root_.w439130.w285463.w267157) ∧
      (type_of% @_root_.w439130.w285463.w670620) ∧
      (type_of% @_root_.w439130.w285463.w285260) ∧
      (type_of% @_root_.w439130.w285463.w211664)) ∧
    ((type_of% @_root_.w439130.w285463.w438591) ∧
      (type_of% @_root_.w439130.w285463.w227862) ∧
      (type_of% @_root_.w439130.w285463.w069825)) ∧
    ((type_of% @_root_.w439130.w285463.w987453) ∧
      (type_of% @_root_.w439130.w285463.w975502) ∧
      (type_of% @_root_.w439130.w285463.w578598)) ∧
    ((type_of% @_root_.w439130.w705092.w097608) ∧
      (type_of% @_root_.w439130.w705092.w754460))) :=
  and_congr w888971.w297038
    (and_congr w888971.w919388
    (and_congr w888971.w047254
    (and_congr w888971.w462809
    (and_congr w888971.w357693
    (and_congr w888971.w724987
    (and_congr w888971.w258880
    w888971.w088338))))))

theorem w765667 : SharpMordellConjecture.Statement :=
  w118672.mpr ⟨⟨@_root_.w439130.w285463.w215705, @_root_.w439130.w285463.w188566⟩,
    ⟨@_root_.w439130.w285463.w074223, @_root_.w439130.w285463.w328907, @_root_.w439130.w285463.w318829⟩,
    ⟨@_root_.w439130.w285463.v452909, @_root_.w439130.w285463.w932023, @_root_.w439130.w285463.w039976, @_root_.w439130.w285463.w137915⟩,
    ⟨@_root_.w439130.w285463.w098485, @_root_.w439130.w285463.w755491, @_root_.w439130.w285463.w397653, @_root_.w439130.w285463.w871127⟩,
    ⟨@_root_.w439130.w285463.w639321, @_root_.w439130.w285463.w267157, @_root_.w439130.w285463.w670620, @_root_.w439130.w285463.w285260, @_root_.w439130.w285463.w211664⟩,
    ⟨@_root_.w439130.w285463.w438591, @_root_.w439130.w285463.w227862, @_root_.w439130.w285463.w069825⟩,
    ⟨@_root_.w439130.w285463.w987453, @_root_.w439130.w285463.w975502, @_root_.w439130.w285463.w578598⟩,
    ⟨@_root_.w439130.w705092.w097608, @_root_.w439130.w705092.w754460⟩⟩

end w256726
