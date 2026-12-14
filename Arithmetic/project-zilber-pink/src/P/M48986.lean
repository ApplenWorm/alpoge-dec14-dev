import P.M80517
import P.M03651
import P.M68534

set_option autoImplicit false
namespace w399838
open w581521
def X.w615816 (F : ℕ → ℕ) (S : w911996) : Prop := ∀ D U₀ R, w424436.w488272 R D U₀ → w693945.w616840 S D U₀ (F R)
theorem J.w800731 {F : J.Sc} {S : w911996} (b : w424436.w659548) (g : w265480 F) (n : w451509 F S) (a : X.w248785 F S) (o : X.w894110 F S) : X.w615816 F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, w942729⟩ := b R D U₀ h
  obtain ⟨-, w590779, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.w043570 s.1)
  exact ⟨⟨w590779, E, p, al, r, q⟩, J.v115716 (J.w788870 s (J.v124077 g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.v124077 g R), _, r2, w942729,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end w399838
