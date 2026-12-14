module
public import P.M36251
public import P.M32287

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w550941 (c : w569116 M) (V : Finset (OnePoint (w637941 P))) (q : ℕ) :
    (Z.w637387 c).v201174 + ∑ x ∈ V, Z.v166931 c x q ≤ c.v201174 := by
  have h1 := Z.w279984 c V q
  have h2 := (Z.w340267 c).2
  linarith

theorem w326374 (c : w569116 M) : (Z.w637387 c).v201174 ≤ c.v201174 := by
  simpa using Z.w550941 c ∅ 0

end w507421
end w883580.Field
