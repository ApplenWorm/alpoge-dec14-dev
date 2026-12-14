module
public import P.M92472
public import Mathlib.Computability.Primrec.Basic

namespace w439130.w409989.w451509

namespace w677608

theorem w858444 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w707496 : Primrec w266310 := by
  unfold w266310 w122845 w669668
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    w858444.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have w354342 : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact w858444.comp (Primrec.const 2) w354342

end w677608

open w677608 in
public theorem w376446 : w677608 :=
  w707496.to_comp

end w439130.w409989.w451509
