module
public import P.M42013
public import P.M86677
public import P.M69789
public import P.M60539

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w458811 (𝔟 : w657597 M) : (Z.w682873 𝔟).v813164 := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (w271316 (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.w738573 (w271316 a b e) (𝔟.b e)
    rw [w314081] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [w314081]
    exact 𝔟.sat.mul _ _ e
  have hsplit : w271316 α β e = α • w271316 (1 : w637941 P) 0 e + β • w271316 (0 : w637941 P) 1 e := by
    ext i j
    simp only [w271316, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (w271316 α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (w645948.v047842 _ _ _).trans (sup_le ?_ ?_)
  · refine (v747052.Sub.w605169 _ _ _).trans ?_
    simpa using key 1 0
  · refine (v747052.Sub.w605169 _ _ _).trans ?_
    simpa using key 0 1

end w507421

end w883580.Field
