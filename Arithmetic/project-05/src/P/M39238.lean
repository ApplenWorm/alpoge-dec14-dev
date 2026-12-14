module
public import P.M20550

@[expose] public section

namespace w439130.w165611.w451509

namespace w075034

theorem w517294 : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem w704130 :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) w517294)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp w517294 w517294) w517294) Primrec.id))
    w517294

end w075034

open w075034 in
theorem w087462 : w075034 :=
  Primrec.of_eq w704130 fun d => by unfold w506014; ring

end w439130.w165611.w451509
