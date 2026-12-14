import P.M99587

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

theorem w010209 (box : w292158) (w794192 : w232644.w240044) : w410007 := by
  intro A q n y z R hn hR w971534 w001209 hy hz
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : w510657 y 1 R := w438137.2 hy
  have hz' : w510657 z 1 R := w438137.2 hz
  have col := mul_le_mul_of_nonneg_left (w794192 A one_pos w971534 w001209 hy' hz' q n hn) w463900
  have part := (box A y z R hR w971534 w001209 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [v166225.w781854]
  nlinarith [part, col]

end w439130.w906888.v602443
