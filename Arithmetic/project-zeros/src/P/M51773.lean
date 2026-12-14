module

public import P.M07298
public import P.M02025

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v249888
open w920300.w296662

theorem w057358 (w117607 : w365421) (gram : w406330) (sub : w990386) (w645201 : w791816)
    (w742607 : w721124) (w845055 : w166246) (one : w413537) : w651431 :=
  fun lim => one lim w117607 sub gram w645201 w742607 w845055

theorem w480264 (w117607 : w365421) (gram : w406330) (sub : w990386) (normal : w661221) (w645201 : w791816)
    (w742607 : w721124) (w845055 : w166246) (one : w413537) (unit : w415993)
    (w599068 : w821288) (w381272 : w416202) : w495261 :=
  w206347 w117607 gram sub normal w645201 w742607
    (w057358 w117607 gram sub w645201 w742607 w845055 one) unit w599068 w381272

end w920300.w296662.w565755.v249888
