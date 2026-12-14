module
public import Mathlib

@[expose] public section

namespace w548559
variable {σ R : Type*} [CommSemiring R]

theorem v925346 (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem w670675 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end w548559
