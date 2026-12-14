module
public import P.M76998

@[expose] public section

namespace w387988

private theorem w719801 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w778678 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem w929445 : w275423 := by
  intro C hC
  have w906346 : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (w778678 4 5)
  have w720662 : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) w906346)
      (Computable.const 14)
  have w509496 : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    w719801.to_comp.comp (Computable.const 3) w720662
  have w579273 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    w719801.to_comp.comp (w778678 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp w509496 w579273

end w387988
