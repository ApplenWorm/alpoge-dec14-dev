module
public import P.M36251
public import P.M53242
public import P.M22073
public import P.M75561

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w996718 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {y : M.F} {n : ℕ} (hy : w327685 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.w625229 (toF g) y n ≤ w628217.v748064 x (Z.w420401 y) (Z.w637387 c) + Z.v166931 c x q := by
  have hd : (w004295 x).det ≠ 0 := by cases x <;> simp [w004295, Matrix.det_fin_two]
  rw [Z.w217888, w569116.w588048 hd (Z.w369857 c) (Z.w584141 hy)]
  exact Z.w679101 c hg hgx hy hq

theorem w016198 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.v748064 (toF g) z ≤ w628217.v748064 x (Z.w420401 z) (Z.w637387 c) + Z.v166931 c x q := by
  rw [Z.w217888]
  exact Z.w240791 c hg hgx hlo hhi hq

end w507421
end w883580.Field
