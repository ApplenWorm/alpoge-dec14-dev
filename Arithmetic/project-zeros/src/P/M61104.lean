module
public import P.M36251
public import P.M17405

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492 Filter

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w887601 {k : ℕ} (D : w904492.v999155 M k) (s : OnePoint (w637941 P)) (y : M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 ((Z.w637387 D.v565840).v892529 s) (Z.w420401 y) := by
  rw [Z.w407224]
  exact Z.w330547 D (w420380 s) y

theorem w016087 {k : ℕ} (D : w904492.v999155 M k) (y : M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 (Z.w637387 D.v565840) (w628217.w220534 (w035765 P) (Z.w420401 y)) := by
  haveI : Infinite (OnePoint (w637941 P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (w628217.w784594 (Z.w637387 D.v565840) (w628217.w220534 (w035765 P) (Z.w420401 y)))
    (Eventually.of_forall fun s => ?_)
  rw [w628217.w714518]
  exact Z.w887601 D s y

end w507421
end w883580.Field
