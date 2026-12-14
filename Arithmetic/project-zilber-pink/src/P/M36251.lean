module
public import P.M18766
public import P.M41177
public import P.M71103

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

def w035765 (P : Nat.Primes) : w143928 (w637941 P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  w143928.v254319 (w637941 P) P.1

theorem w015831 (P : Nat.Primes) : (w035765 P).Q 0 = 1 := by
  simp [w143928.Q]

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

def w637387 (c : w569116 M) : w628217 (w035765 P) R := (Z.w369857 c).w034975 (w035765 P) 0

theorem w407224 (c : w569116 M) (s : OnePoint (w637941 P)) : (Z.w637387 c).v892529 s = Z.w520393 c (v749107 s) := by
  unfold w637387
  rw [w569116.w209835]
  cases s <;> rfl

theorem w217888 (c : w569116 M) (s : OnePoint (w637941 P)) (z : R.F) :
    w628217.v748064 s z (Z.w637387 c) = (Z.w369857 c).v748064 (w004295 s) z := by
  unfold w637387
  rw [w569116.w221622, w015831, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem w340267 (c : w569116 M) : (Z.w637387 c).w106031 ∧ (Z.w637387 c).v201174 ≤ (Z.w369857 c).v201174 := by
  have h := (Z.w369857 c).w601979 (Λ := w035765 P) 0
  rw [w015831, NNReal.coe_one, div_one] at h
  exact h

theorem w420380 (s : OnePoint (w637941 P)) : v749107 s ≠ 0 := by
  cases s <;> simp [v749107]

theorem w981886 (c : w569116 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.w637387 c).v008408 = (c.v892529 p).v008408 := by
  rw [← w628217.w821571 (Z.w637387 c) OnePoint.infty, w407224]
  exact Z.w426737 c (w420380 _) hp

theorem w596685 (c : w569116 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : w225675 (Z.w637387 c) = w225675 (c.v892529 p) := by
  rw [← w628217.w528274 (Z.w637387 c) OnePoint.infty]
  have h : w225675 ((Z.w637387 c).v892529 OnePoint.infty) ^ 2 = w225675 (c.v892529 p) ^ 2 := by
    rw [w560912.w748461, w560912.w748461, w628217.w821571, Z.w981886 c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end w507421
end w883580.Field
