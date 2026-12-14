module
public import P.M10891
public import P.M93060

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.w507421
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w757567 (A : ℝ≥0) (y : M.F) : Z.w420401 (y.v311397 A) = (Z.w420401 y).v311397 A :=
  w560912.w444383 _ _ _ A y

theorem w817772 (t : ℝ≥0) (y : M.F) : Z.w420401 (t • y) = t • Z.w420401 y :=
  w560912.w903514 _ _ _ t y

theorem w767305 (y : M.F) : Z.w420401 y.w219048 = (Z.w420401 y).w219048 := by
  unfold w560912.w219048
  rw [(Z.w194888 y).1]
  exact w560912.w014939 dense_univ fun a _ => by simp only [w420401, w560912.w040377, w560912.w328518]

end w883580.Field.w507421
