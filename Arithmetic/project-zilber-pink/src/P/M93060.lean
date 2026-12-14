module
public import P.M10891
import P.M17602
import P.M20991

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace w883580.Field.w507421
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

@[simp] theorem w345391 (y : M.F) (a : ℝ) : (Z.w420401 y).step a = Z.red (y.step a) :=
  w560912.w040377 _ _ _ y a

theorem w194888 (y : M.F) : (Z.w420401 y).v463997 = y.v463997 ∧ w225675 (Z.w420401 y) = w225675 y := by
  have hn : w225675 (Z.w420401 y) = w225675 y :=
    (w560912.w023146 (Z.red (κ := Unit)) (fun S => Z.w884336 S) Z.w771813 y y).2
  refine ⟨?_, hn⟩
  have hip : w530770 (Z.w420401 y) (Z.w420401 y) ≤ w530770 y y := by
    unfold w530770
    rw [dist_self, dist_self, hn]
  have hl : w560912.w663959 (Z.w420401 y) (Z.w420401 y) = w560912.w663959 y y :=
    w560912.w047084.w202104 (Z.red (κ := Unit)) (fun S => Z.w884336 S) Z.w771813 hip
  simp only [w560912.v463997, w560912.v008408, hl]

theorem w191662 (x y : M.F) : w530770 x y ≤ w530770 (Z.w420401 x) (Z.w420401 y) :=
  (w560912.w023146 (Z.red (κ := Unit)) (fun S => Z.w884336 S) Z.w771813 x y).1

theorem w429674 (y y' : M.F) : dist (Z.w420401 y) (Z.w420401 y') ≤ dist y y' := by
  have h := (w560912.w670827 (Z.red (κ := Unit)) (fun S => Z.w884336 S) Z.w771813).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end w883580.Field.w507421
