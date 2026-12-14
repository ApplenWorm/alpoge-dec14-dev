import P.M33879
import P.M86607
import P.M94339
import P.M26016
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 MvPolynomial
open w933418 (w940399 v159054 v083616 w289150 Over)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' N d : ℕ} {a a' : w289150 e.w 𝒞 e.s L}
  {b b' : w289150 e.w 𝒞 e.s L'} {κ κ' : w427199 D.n (w119390 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : w427199 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : w427199 D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ w784683 D p 3) (m' : κ' ∈ w784683 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (w166225 : 3 ∣ L') (h : w940399 D D d α)
  (h' : w940399 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * w342685 p α = w342685 p α' * κ)
include h3 m m' c l w166225 h h' o o' t
omit h3 m m' c l w166225 h h' o o' t
theorem w298619 : w334143 := w581521.w380013.w786381.up ( w749474.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨w440814 β, w093955 β, fun s r h i f t =>
  w054314 s r i _ (w820787 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => w746789 β h, fun P => ⟨w724033 P h, w359497 (w724033 P h)⟩,
    fun _ c => w572866 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l w166225 m k k' o o' t => w737122 h3 m m' c l w166225 k k' o o' t h⟩⟩)
end w581521.w380013.X
