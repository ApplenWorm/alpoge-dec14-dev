import P.M86133

namespace w439130.w893729.v234420

open w902588

theorem v524025 (h1 : w546834) (h2 : w295280) (h3 : w827898) (h4 : w935780) (h5 : w850346) (w911673 : w351401)
    (h7 : w005729) (w376869 : w696108) (w004267 : w441424) (w754179 : w044679) (w206190 : w791722) (h12 : w785061) (h13 : w282798)
    (w428469 : w147169) (w147580 : w864754) (w306891 : w874261) (w299581 : w553775) (w643135 : w623913) :
    w325526 → w984841.w387482 → Val.v602443 → v602443 := fun c d v =>
  have deriv' : v687292 := h1 c
  have w462613 : v249888 := h2 c deriv'
  have indep' : Indep := h3 c deriv' w462613
  have w139166 : w786087 := h4 c
  have w304465 : w179268 := h5
  have w573998 : v622112 := w911673 c w462613 indep' w139166 w304465
  have w502674 : v572155 := h7 c w139166 w573998
  have w885677 : w262670 := w376869 c w139166 w502674
  have w231825 : w334899 := w004267 c d
  have canon' : v410370 := w754179 c deriv' w304465 w231825
  have dim' : w964388 := w206190 c
  have w502181 : w738162 := h12 c indep' canon' dim'
  have w048307 : w735304 := h13 c canon'
  have w458074 : w334822 := w428469 c
  have w403665 : w206550 := w147580 v.w604689 v.traceForm w502181 w048307 w458074
  have product' : v983624 := w306891
  have exists' : Exists := w299581 c product'
  have w214483 : v651840 := w643135 c
  ⟨deriv', w462613, w573998, w885677, canon', dim', w502181, w048307, w458074, w403665, exists', w214483⟩

end w439130.w893729.v234420
