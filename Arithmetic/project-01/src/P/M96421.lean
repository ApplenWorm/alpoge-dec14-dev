import P.M73263
set_option autoImplicit false

namespace w901613.w546555
open MvPolynomial E291425

theorem w682678.v585129 {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → w704041 κ 1} {q : w704041 κ 2} (h : w682678 m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end w901613.w546555
