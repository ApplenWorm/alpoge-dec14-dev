import P.M59388
import P.M80107
import P.M75743

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443.w232644

namespace w072249
variable {A : v166225}

theorem w738596 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) (hz : w904492.w327685 z R)
    (i : ℤ) : w978240 A ℓ y z R i =
      (w839409 R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (w438137.2 hy).w823686 one_pos (w438137.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [w978240, w882117.index, w119088.w084239, w119088.w645236, h, v631890.conv]

end w072249

open w072249 in
theorem w484866 (good : w232644.w133264) : w072249 := by
  intro A y z R i w971534 w001209 hy hz
  have hg := w665351.w432028 good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨w971534.2 _, w001209.2 _⟩) i
  simp only [w738596 _ hy hz]
  exact ⟨hg.fin.v254817, hg.fin.v406039⟩

end w439130.w906888.v602443.Box

