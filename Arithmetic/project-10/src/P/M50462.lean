module
public import P.M36394

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial w439130.V.v801307

private theorem w148269 {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem w238310 : w362138 := by
  refine ⟨?_, fun γ α R S _ _ f c g => w148269 f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [w101214, map_rename, map_monomial]

end w439130.v262029.w487073.w836271
