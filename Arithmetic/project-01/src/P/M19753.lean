import P.M98351
import P.M71003
import P.M62008
import P.M89617

namespace w439130.w906888.v602443
open w439130.w906888.w682013

theorem w541803 (w903181 : w292158) (w162961 : w161873) (step : w220848) (extension : w113662)
    (invariant : w330469) (lipschitz : w849715) (indicator : w062100) (w525896 : w410007)
    (w853319 : w919065) (w599225 : w367644) (w617739 : w474591) (cross : w111904)
    (w467412 : w589591) (triangle : w970708) (index : w994861)
    (w701285 : w935062) (height : w582614) (reduction : w826909) (w464261 : w261128)
    (w374879 : w306211) (level : w036099) : w333373 := fun A =>
  { nonneg := by norm_num
    box := ⟨w903181 A, w162961 A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, w525896 A, w853319 A, w599225 A, w617739 A, cross A⟩
    len := ⟨w467412 A, triangle A, index A⟩
    w482450 := ⟨w701285 A, @height A, @reduction A, @w464261 A, @w374879 A, @level A⟩ }

end w439130.w906888.v602443
