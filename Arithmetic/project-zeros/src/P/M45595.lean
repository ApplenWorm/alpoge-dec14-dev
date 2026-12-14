module
public import P.M10757
public import P.M22073
public import P.M47583

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w954458 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {y : M.F} {n : ℕ} (hy : w327685 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.w625229 (toF g) y n ≤ w530770 (Z.w420401 y) (Z.w520393 c (w110438 (w004295 x))) + Z.v166931 c x q := by
  have hG := Z.w679101 c hg hgx hy hq
  have hd : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hyR := Z.w584141 hy
  rw [← w569116.w588048 hd (Z.w369857 c) hyR] at hG
  have hf := w569116.w863831 hd (Z.w369857 c) (Z.w420401 y)
  have he : Z.w520393 c (w110438 (w004295 x)) = (Z.w369857 c).v892529 (w110438 (w004295 x)) := rfl
  rw [he]
  linarith

end w507421

end w883580.Field
