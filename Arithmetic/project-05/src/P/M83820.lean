module
public import P.M01553

@[expose] public section

namespace w439130.w859866.w451509

private theorem w043436 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w231013 :
    Primrec fun x : ℕ × ℕ × ℕ => w494302 x.1 x.2.1 x.2.2 :=
  w043436.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem w803907 :
    Primrec fun x : ℕ × ℕ × ℕ => w812922 x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) w231013))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem w200963 : w513201 :=
  w803907.to_comp

end w439130.w859866.w451509
