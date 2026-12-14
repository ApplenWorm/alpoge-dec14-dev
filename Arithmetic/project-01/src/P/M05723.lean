import P.M02962

set_option autoImplicit false

open MvPolynomial w341306

namespace w675311.D

attribute [local irreducible] w141595 w547636 w770926

theorem w854008 : w591775 → w230302 → w477144 → ∀ a b, 0 < a → 0 < b → w011840 a b := by
  intro o fib w504903 a b ha hb s N n d t E _ _ x ψ top w281695 w113447
  obtain ⟨𝒯, fin, hT⟩ := w556393.w961102 x ψ
  obtain ⟨p, m, τ, π, g, w465623, w837908, ga, fr⟩ := fib s N n d a b E (w770926 x) 𝒯 ha hb w281695 fin
    fun T q O w628036 l => ⟨_, 1, w113447 O ((hT O w628036).1 ⟨T, q, l⟩), (o.w547636 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, w504903 E _ t p m x ψ τ π top w465623 w837908 fun O w628036 => by simpa only [hT O w628036, w767388] using fr O w628036,
    fun α => w556393.v704056 _ _ _ _ (ga α)⟩

end w675311.D
