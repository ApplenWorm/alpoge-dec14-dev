module
public import P.M96274

@[expose] public section

namespace w387988

open MvPolynomial w804548

theorem w824592 : w643988 := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [w014778]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.w014778 i) (f.form e)).symm

end w387988
