import P.M49544
import P.M85275
import P.M84615
import P.M47004
import P.M88936
import P.M19659
import P.M51242

namespace w439130.w363232
open w351061

def w704592 (n : ℕ) : ℕ := w719260 3 (12 * n + 90)

def w636332 (d n : ℕ) : ℕ := w719260 2 (2500 * 2 ^ d * (n + 2))

def w221412 (d n : ℕ) : ℕ := w719260 (100 * (d + 1)) (d + n)

theorem w169102 (n : ℕ) : w481361 (1 / (n + 1)) (w704592 n) := w398142 n

theorem w361997 (d n : ℕ) : w588642 d (1 / (n + 1)) (w636332 d n) := w230949 d n

theorem w882926 (d n : ℕ) : w725609 d (1 / (n + 1)) (w221412 d n) := w966260.w571763 d n

theorem w159366 : Primrec₂ w719260 := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = w719260 h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, w719260]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((v823908.w683069 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem w798918 : Primrec w704592 :=
  w159366.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem w240074 : Primrec₂ w636332 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => w719260 2 (c * w719260 1 d * (n + 2)) :=
    w159366.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (w159366.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem w426726 : Primrec₂ w221412 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => w719260 (c * (d + 1)) (d + n) :=
    w159366.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end w439130.w363232
