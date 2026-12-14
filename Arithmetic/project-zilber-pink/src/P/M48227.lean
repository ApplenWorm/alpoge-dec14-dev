module
public import P.M87682

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

def w369857 (c : w569116 M) : w569116 R where
  step a := Z.w692982 (c.step a)
  fin := by
    have : (Set.range fun a => Z.w692982 (c.step a)) = Z.w692982 '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.w516638 (c.deg a)).1
  anti _ _ h := Z.w098200 (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.w074322, Z.w771813]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.w074322, Z.w516836]⟩

def w520393 (c : w569116 M) (p : w637941 P × w637941 P) : R.F := (Z.w369857 c).v892529 p

def w331390 (𝔟 : w657597 M) (x : OnePoint (w637941 P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.w682873 𝔟 e).map (w194193 (w004295 x) q e)

def v121985 (𝔟 : w657597 M) (x : OnePoint (w637941 P)) (q : ℕ) : ℝ := q * 𝔟.v857391 - w322504.w553964 (Z.w331390 𝔟 x q)

def v166931 (c : w569116 M) (x : OnePoint (w637941 P)) (q : ℕ) : ℝ := ∫ a, Z.v121985 (c.step a) x q

end w507421

end w883580.Field
