import P.M36312

namespace w439130.w906888

structure w356907 : Prop where
  code : w468283
  w611455 : w627682
  denominator : w452771
  finite : w714958
  infinite : w319393
  kernel : w312954
  w215121 : w623336
  w297015 : w567924
  extend : w093355
  value : w074755
  generators : w552213
  w023846 : w208832
  conductor : w520344
  maximal : w196673
  w031737 : w064096
  power : w635604
  symbol : w887806
  w152118 : w828221
  w324956 : w231784
  w264994 : w505814
  normal : w669695
  inverse : w762422
  parameter : w184344
  small : w924804
  monomial : w159064
  shift : w779152
  order : w566316
  flag : w123130
  w721609 : w701582
  presentation : w272917
  data : w500057

theorem w770122 (h : w356907) : w894115 :=
  have w023846 := h.w023846 h.w297015 h.value
  h.data (h.presentation (h.w215121 h.code h.w611455 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    w023846 h.w264994
    (h.flag h.conductor
      (h.w324956 h.w297015 (h.symbol h.w297015 h.value (h.generators h.w297015 h.value) w023846
        (h.power (h.w031737 h.maximal))) (h.w152118 h.w297015))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.w721609

end w439130.w906888
