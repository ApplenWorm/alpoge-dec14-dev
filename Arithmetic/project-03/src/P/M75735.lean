import P.M80970
import P.M14500

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

theorem w317884 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : v574918 r) :
    w569591 p K r m y ≠ 0 := by
  have w573381 : (w317477 p (w049505 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) :=
    w711854.w995281 (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m))
  have hx : w569591 p K r m y = (w317477 p (w049505 r m) K y).coeff 0 ^ p ^ (w049505 r m y - 1) := by
    simp only [w569591, w199037, aeval_X]
  rw [hx, w573381]
  exact pow_ne_zero _ (X_ne_zero _)

theorem w670304 : w383706 := by
  intro p _ r m g w300491 w670035 h
  have h0 : (w569591 p (w357961.w080701.w702044 p) r m v574918.v599770 * w569591 p (w357961.w080701.w702044 p) r m v574918.v641011) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (w317884 p _ r m _) (w317884 p _ r m _))
  exact mul_left_cancel₀ h0 h

end w439130.A
