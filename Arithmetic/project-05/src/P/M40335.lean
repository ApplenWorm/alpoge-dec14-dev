import P.M08044
import P.M26577

namespace w439130.v599322
open w351061

theorem w767240 : w146145 := by
  intro n A x hA h
  refine v298554.w994180 ?_ (E.v798222.w579723 n A h)
  have h₁ : w719260 1 x + 1 ≤ w719260 1 (x + 1) := E.w980052.w808776 1 x 1
  have h₂ : 2 * w719260 2 x ≤ w719260 2 (x + 1) :=
    calc 2 * w719260 2 x = 2 ^ (w719260 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ w719260 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ w719260 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ w719260 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end w439130.v599322
