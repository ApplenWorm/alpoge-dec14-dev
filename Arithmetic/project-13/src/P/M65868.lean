import P.M00037
import P.M47155

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w963124
variable {A : v166225}

theorem w902781 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : w510657 y 1 R) (hz : w510657 z 1 R) (i : ℤ) :
    (w232644.w839409 R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      w978240 A ℓ y z R i := by
  have h := hy.w823686 one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [w232644.w882117.index, w232644.w119088.w084239, w232644.w119088.w645236, w978240, h, v631890.conv]

end w963124

theorem w335373 (w484530 : w232644.w119088) : w963124 := by
  intro A ℓ y z R hy hz
  have hy' : w510657 y 1 R := w438137.2 hy
  have hz' : w510657 z 1 R := w438137.2 hz
  rw [w484530 A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [w963124.w902781 ℓ hy' hz' i]

end w439130.w906888.v602443.Box
