import P.M34751
import P.M02821
import P.M21872
import P.M47004

namespace w439130.w409989.w451509

def w207374 (n : ℕ) : ℕ := w351061.w719260 3 (36 * n + 180)

def w760124 (q t : ℕ) : ℕ := w351061.w719260 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem w848533 : w320756 w207374 := fun n => w439130.w621104 n

theorem w573878 : w710278 w760124 := fun _ t hq =>
  w439130.v262029.w451509.w139836.w042895.w812069 hq 1 t

private theorem w043436 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w277213 : Computable w207374 :=
  (w240401.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem w647667 : Computable₂ w760124 := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (w043436.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (w240401.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem w062004 :
    w311939 (w898079 w760124) ∧ w305345 (w566258 w760124) ∧
      w670901 (w875030 w207374) ∧ w243711 (w925273 w207374) ∧
      w071449 (w744005 w207374) ∧
      w062807 (w278045 (w207374 0)) ∧
      w057618 (w667089 (w207374 0)) ∧ w736104 (w599756 w760124) ∧
      w676085 (w547443 w207374) ∧
      w464494 10 (w266310 (w207374 63)) :=
  w703117 w848533 w573878

theorem w076762 :
    Computable₂ (w414469 (w898079 w760124)) ∧ Computable₂ (w566258 w760124) ∧
      Computable (w875030 w207374) ∧ Computable (w278045 (w207374 0)) ∧
      Computable₂ (w667089 (w207374 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w599756 w760124 x.1 x.2.1 x.2.2) ∧
      Computable (w547443 w207374) ∧ Computable w266310 :=
  w225501 w277213 w647667

end w439130.w409989.w451509
