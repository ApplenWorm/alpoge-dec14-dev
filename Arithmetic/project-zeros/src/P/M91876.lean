module
public import P.M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field
open w357961 w903466 w904492

def w025540 {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

def w630965 (𝔟 : w657597 M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1)))
    (B.v847465 (w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ B.T.w857491 E (B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1))))).toReal

end v640539
end w883580.Field
