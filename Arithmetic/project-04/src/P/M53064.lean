import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w337289

variable {B : Type*} [CommRing B]

theorem w492822 (d : Derivation ℤ B B) (u v : B) (h : u * v = 1) : d v = -(v ^ 2) * d u := by
  have e := congrArg d h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
  linear_combination v * e - d v * h

theorem w253132 (d : Derivation ℤ B B) (x y l X Y t k ℓ w862646 w501625 : B)
    (ex : y ^ 2 = x ^ 3 - (1 + l) * x ^ 2 + l * x) (w417174 : Y ^ 2 = X ^ 3 - (1 + l) * X ^ 2 + l * X)
    (w368920 : (X - x) * t = 1) (hdx : d x = 2 * y) (hdy : d y = 3 * x ^ 2 - 2 * (1 + l) * x + l)
    (hdl : d l = 0) (w311473 : d X = 2 * k * Y) (w879496 : d Y = k * (3 * X ^ 2 - 2 * (1 + l) * X + l))
    (hℓ : ℓ = (Y - y) * t) (hx3 : w862646 = ℓ ^ 2 + (1 + l) - X - x) (w722886 : w501625 = -(ℓ * (w862646 - X) + Y)) :
    d w862646 = 2 * (k + 1) * w501625 ∧ d w501625 = (k + 1) * (3 * w862646 ^ 2 - 2 * (1 + l) * w862646 + l) ∧
      w501625 ^ 2 = w862646 ^ 3 - (1 + l) * w862646 ^ 2 + l * w862646 := by
  have hs : IsUnit (X - x) := isUnit_iff_exists_inv.mpr ⟨_, w368920⟩
  have hdt : d t = -(t ^ 2) * (2 * k * Y - 2 * y) := by
    rw [w492822 d (X - x) t w368920, map_sub, w311473, hdx]
  have w016899 : d ℓ = (k * (3 * X ^ 2 - 2 * (1 + l) * X + l) - (3 * x ^ 2 - 2 * (1 + l) * x + l)) * t +
      (Y - y) * (-(t ^ 2) * (2 * k * Y - 2 * y)) := by
    rw [hℓ, Derivation.leibniz, map_sub, w879496, hdy, hdt, smul_eq_mul, smul_eq_mul]; ring
  have w272981 : d w862646 = 2 * ℓ * d ℓ - 2 * k * Y - 2 * y := by
    rw [hx3, map_sub, map_sub, map_add, map_add, pow_two, Derivation.leibniz, Derivation.map_one_eq_zero,
      hdl, w311473, hdx]; simp only [smul_eq_mul]; ring
  have w012966 : d w501625 = -(d ℓ * (w862646 - X) + ℓ * (d w862646 - 2 * k * Y) + k * (3 * X ^ 2 - 2 * (1 + l) * X + l)) := by
    rw [w722886, map_neg, map_add, Derivation.leibniz, map_sub, w311473, w879496, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · have key : (X - x) ^ 3 * (d w862646 - 2 * (k + 1) * w501625) = 0 := by
      rw [w272981, w016899]
      subst w722886; subst hx3; subst hℓ
      linear_combination (-2*(-Y + y)*(k - 1)) * ex + (2*(-Y + y)*(k - 1)) * w417174 + (2*(-Y + y)*(-3*X^4*k*t + 2*X^3*k*l*t + 6*X^3*k*t*x + 2*X^3*k*t - X^3*k + 2*X^3 + X^2*Y^2*k*t^2 - X^2*Y^2*t^2 - 4*X^2*k*l*t*x - X^2*k*l*t + X^2*k*l - X^2*k*t^2*y^2 - 3*X^2*k*t*x^2 - 4*X^2*k*t*x + X^2*k - 2*X^2*l*t*x + X^2*l*t - X^2*l + X^2*t^2*y^2 + 3*X^2*t*x^2 - 2*X^2*t*x - 3*X^2*x - X^2 - 2*X*Y^2*k*t^2*x + X*Y^2*k*t + 2*X*Y^2*t^2*x - X*Y^2*t + 2*X*k*l*t*x^2 + 2*X*k*l*t*x - X*k*l + 2*X*k*t^2*x*y^2 + 2*X*k*t*x^2 - X*k*t*y^2 + 4*X*l*t*x^2 - 2*X*l*t*x + X*l - 2*X*t^2*x*y^2 - 6*X*t*x^3 + 4*X*t*x^2 + X*t*y^2 + 3*X*x^2 + Y^2*k*t^2*x^2 - Y^2*k*t*x + Y^2*k - Y^2*t^2*x^2 + Y^2*t*x - Y^2 - k*l*t*x^2 - k*l*x^2 + k*l*x - k*t^2*x^2*y^2 + k*t*x*y^2 + k*x^3 - k*x^2 - k*y^2 - 2*l*t*x^3 + l*t*x^2 + l*x^2 - l*x + t^2*x^2*y^2 + 3*t*x^4 - 2*t*x^3 - t*x*y^2 - 2*x^3 + x^2 + y^2)) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (X - x) ^ 4 * (d w501625 - (k + 1) * (3 * w862646 ^ 2 - 2 * (1 + l) * w862646 + l)) = 0 := by
      rw [w012966, w272981, w016899]
      subst w722886; subst hx3; subst hℓ
      linear_combination (-3*X^3*k + 2*X^2*k*l + 3*X^2*k*x + 2*X^2*k - 2*X^2*l + 6*X^2*x - 2*X^2 + 2*X*k*l*x - 3*X*k*l - 6*X*k*x^2 + 2*X*k*x - 2*X*l*x + 3*X*l - 3*X*x^2 - 2*X*x + 6*Y*k*y - 6*Y*y - k*l*x^2 + 3*k*x^3 - k*x^2 - 3*k*y^2 + l*x^2 + x^2 + 3*y^2) * ex + (3*X^3 + X^2*k*l - 3*X^2*k*x + X^2*k - X^2*l - 6*X^2*x - X^2 - 2*X*k*l*x + 6*X*k*x^2 - 2*X*k*x + 2*X*l*x + 3*X*x^2 + 2*X*x + 3*Y^2*k - 3*Y^2 - 6*Y*k*y + 6*Y*y - 2*k*l*x^2 + 3*k*l*x - 2*k*x^2 + 2*l*x^2 - 3*l*x - 3*x^3 + 2*x^2) * w417174 + (6*X^6*k - 9*X^5*Y^2*k*t^2 + 18*X^5*Y*k*t^2*y - 7*X^5*k*l - 9*X^5*k*t^2*y^2 - 15*X^5*k*x - 7*X^5*k + 6*X^4*Y^2*k*l*t^2 + 27*X^4*Y^2*k*t^2*x + 6*X^4*Y^2*k*t^2 - 7*X^4*Y^2*k*t + 6*X^4*Y^2*t - 12*X^4*Y*k*l*t^2*y - 54*X^4*Y*k*t^2*x*y - 12*X^4*Y*k*t^2*y + 10*X^4*Y*k*t*y - 8*X^4*Y*t*y + 2*X^4*k*l^2 + 6*X^4*k*l*t^2*y^2 + 19*X^4*k*l*x + 6*X^4*k*l + 27*X^4*k*t^2*x*y^2 + 6*X^4*k*t^2*y^2 - 3*X^4*k*t*y^2 + 9*X^4*k*x^2 + 19*X^4*k*x + 2*X^4*k + 4*X^4*l*x - 2*X^4*l + 2*X^4*t*y^2 - 6*X^4*x^2 + 4*X^4*x + 3*X^3*Y^4*k*t^3 - 3*X^3*Y^4*t^3 - 6*X^3*Y^3*k*t^3*y + 6*X^3*Y^3*t^3*y - 18*X^3*Y^2*k*l*t^2*x - 3*X^3*Y^2*k*l*t^2 + 4*X^3*Y^2*k*l*t - 27*X^3*Y^2*k*t^2*x^2 - 18*X^3*Y^2*k*t^2*x + 16*X^3*Y^2*k*t*x + 4*X^3*Y^2*k*t - 3*X^3*Y^2*k - 6*X^3*Y^2*l*t^2*x + 3*X^3*Y^2*l*t^2 - 4*X^3*Y^2*l*t + 9*X^3*Y^2*t^2*x^2 - 6*X^3*Y^2*t^2*x - 12*X^3*Y^2*t*x - 4*X^3*Y^2*t + 6*X^3*Y^2 + 36*X^3*Y*k*l*t^2*x*y + 6*X^3*Y*k*l*t^2*y - 6*X^3*Y*k*l*t*y + 6*X^3*Y*k*t^3*y^3 + 54*X^3*Y*k*t^2*x^2*y + 36*X^3*Y*k*t^2*x*y - 22*X^3*Y*k*t*x*y - 6*X^3*Y*k*t*y + 6*X^3*Y*k*y + 12*X^3*Y*l*t^2*x*y - 6*X^3*Y*l*t^2*y + 6*X^3*Y*l*t*y - 6*X^3*Y*t^3*y^3 - 18*X^3*Y*t^2*x^2*y + 12*X^3*Y*t^2*x*y + 14*X^3*Y*t*x*y + 6*X^3*Y*t*y - 6*X^3*Y*y - 6*X^3*k*l^2*x - X^3*k*l^2 - 18*X^3*k*l*t^2*x*y^2 - 3*X^3*k*l*t^2*y^2 + 2*X^3*k*l*t*y^2 - 15*X^3*k*l*x^2 - 17*X^3*k*l*x - X^3*k*l - 3*X^3*k*t^3*y^4 - 27*X^3*k*t^2*x^2*y^2 - 18*X^3*k*t^2*x*y^2 + 6*X^3*k*t*x*y^2 + 2*X^3*k*t*y^2 + 3*X^3*k*x^3 - 15*X^3*k*x^2 - 6*X^3*k*x - 3*X^3*k*y^2 - 2*X^3*l^2*x + X^3*l^2 - 6*X^3*l*t^2*x*y^2 + 3*X^3*l*t^2*y^2 - 2*X^3*l*t*y^2 - 7*X^3*l*x^2 + X^3*l*x + X^3*l + 3*X^3*t^3*y^4 + 9*X^3*t^2*x^2*y^2 - 6*X^3*t^2*x*y^2 - 2*X^3*t*x*y^2 - 2*X^3*t*y^2 + 15*X^3*x^3 - 7*X^3*x^2 - 2*X^3*x - 9*X^2*Y^4*k*t^3*x + 3*X^2*Y^4*k*t^2 + 9*X^2*Y^4*t^3*x - 3*X^2*Y^4*t^2 + 18*X^2*Y^3*k*t^3*x*y - 6*X^2*Y^3*k*t^2*y - 18*X^2*Y^3*t^3*x*y + 6*X^2*Y^3*t^2*y + 18*X^2*Y^2*k*l*t^2*x^2 + 9*X^2*Y^2*k*l*t^2*x - 6*X^2*Y^2*k*l*t*x - 3*X^2*Y^2*k*l*t + 4*X^2*Y^2*k*l + 9*X^2*Y^2*k*t^2*x^3 + 18*X^2*Y^2*k*t^2*x^2 - 15*X^2*Y^2*k*t*x^2 - 6*X^2*Y^2*k*t*x - 3*X^2*Y^2*k*x + 4*X^2*Y^2*k + 18*X^2*Y^2*l*t^2*x^2 - 9*X^2*Y^2*l*t^2*x + 6*X^2*Y^2*l*t*x + 3*X^2*Y^2*l*t - 4*X^2*Y^2*l - 27*X^2*Y^2*t^2*x^3 + 18*X^2*Y^2*t^2*x^2 + 9*X^2*Y^2*t*x^2 + 6*X^2*Y^2*t*x - 6*X^2*Y^2*x - 4*X^2*Y^2 - 36*X^2*Y*k*l*t^2*x^2*y - 18*X^2*Y*k*l*t^2*x*y + 6*X^2*Y*k*l*t*x*y + 6*X^2*Y*k*l*t*y - 6*X^2*Y*k*l*y - 18*X^2*Y*k*t^3*x*y^3 - 18*X^2*Y*k*t^2*x^3*y - 36*X^2*Y*k*t^2*x^2*y + 6*X^2*Y*k*t^2*y^3 + 24*X^2*Y*k*t*x^2*y + 6*X^2*Y*k*t*x*y - 6*X^2*Y*k*y - 36*X^2*Y*l*t^2*x^2*y + 18*X^2*Y*l*t^2*x*y - 6*X^2*Y*l*t*x*y - 6*X^2*Y*l*t*y + 6*X^2*Y*l*y + 18*X^2*Y*t^3*x*y^3 + 54*X^2*Y*t^2*x^3*y - 36*X^2*Y*t^2*x^2*y - 6*X^2*Y*t^2*y^3 - 12*X^2*Y*t*x^2*y - 6*X^2*Y*t*x*y + 6*X^2*Y*y + 6*X^2*k*l^2*x^2 + 3*X^2*k*l^2*x + 18*X^2*k*l*t^2*x^2*y^2 + 9*X^2*k*l*t^2*x*y^2 - 3*X^2*k*l*t*y^2 + X^2*k*l*x^3 + 15*X^2*k*l*x^2 + 3*X^2*k*l*x + 2*X^2*k*l*y^2 + 9*X^2*k*t^3*x*y^4 + 9*X^2*k*t^2*x^3*y^2 + 18*X^2*k*t^2*x^2*y^2 - 3*X^2*k*t^2*y^4 - 9*X^2*k*t*x^2*y^2 - 3*X^2*k*x^4 + X^2*k*x^3 + 6*X^2*k*x^2 + 3*X^2*k*x*y^2 + 2*X^2*k*y^2 + 6*X^2*l^2*x^2 - 3*X^2*l^2*x + 18*X^2*l*t^2*x^2*y^2 - 9*X^2*l*t^2*x*y^2 + 3*X^2*l*t*y^2 - 3*X^2*l*x^3 + 9*X^2*l*x^2 - 3*X^2*l*x - 2*X^2*l*y^2 - 9*X^2*t^3*x*y^4 - 27*X^2*t^2*x^3*y^2 + 18*X^2*t^2*x^2*y^2 + 3*X^2*t^2*y^4 + 3*X^2*t*x^2*y^2 - 9*X^2*x^4 - 3*X^2*x^3 + 6*X^2*x^2 + 6*X^2*x*y^2 - 2*X^2*y^2 + 9*X*Y^4*k*t^3*x^2 - 6*X*Y^4*k*t^2*x + 3*X*Y^4*k*t - 9*X*Y^4*t^3*x^2 + 6*X*Y^4*t^2*x - 3*X*Y^4*t - 18*X*Y^3*k*t^3*x^2*y + 12*X*Y^3*k*t^2*x*y - 6*X*Y^3*k*t*y + 18*X*Y^3*t^3*x^2*y - 12*X*Y^3*t^2*x*y + 6*X*Y^3*t*y - 6*X*Y^2*k*l*t^2*x^3 - 9*X*Y^2*k*l*t^2*x^2 + 6*X*Y^2*k*l*t*x - 2*X*Y^2*k*l*x - 3*X*Y^2*k*l - 6*X*Y^2*k*t^2*x^3 + 10*X*Y^2*k*t*x^3 + 6*X*Y^2*k*x^2 - 2*X*Y^2*k*x - 18*X*Y^2*l*t^2*x^3 + 9*X*Y^2*l*t^2*x^2 - 6*X*Y^2*l*t*x + 2*X*Y^2*l*x + 3*X*Y^2*l + 27*X*Y^2*t^2*x^4 - 18*X*Y^2*t^2*x^3 - 6*X*Y^2*t*x^3 + 3*X*Y^2*x^2 + 2*X*Y^2*x + 12*X*Y*k*l*t^2*x^3*y + 18*X*Y*k*l*t^2*x^2*y + 6*X*Y*k*l*t*x^2*y - 12*X*Y*k*l*t*x*y + 6*X*Y*k*l*y + 18*X*Y*k*t^3*x^2*y^3 + 12*X*Y*k*t^2*x^3*y - 12*X*Y*k*t^2*x*y^3 - 22*X*Y*k*t*x^3*y + 6*X*Y*k*t*x^2*y + 6*X*Y*k*t*y^3 + 36*X*Y*l*t^2*x^3*y - 18*X*Y*l*t^2*x^2*y - 6*X*Y*l*t*x^2*y + 12*X*Y*l*t*x*y - 6*X*Y*l*y - 18*X*Y*t^3*x^2*y^3 - 54*X*Y*t^2*x^4*y + 36*X*Y*t^2*x^3*y + 12*X*Y*t^2*x*y^3 + 14*X*Y*t*x^3*y - 6*X*Y*t*x^2*y - 6*X*Y*t*y^3 - 2*X*k*l^2*x^3 - 3*X*k*l^2*x^2 - 6*X*k*l*t^2*x^3*y^2 - 9*X*k*l*t^2*x^2*y^2 - 6*X*k*l*t*x^2*y^2 + 6*X*k*l*t*x*y^2 + 2*X*k*l*x^4 - 3*X*k*l*x^3 - 3*X*k*l*x^2 + 2*X*k*l*x*y^2 - 3*X*k*l*y^2 - 9*X*k*t^3*x^2*y^4 - 6*X*k*t^2*x^3*y^2 + 6*X*k*t^2*x*y^4 + 12*X*k*t*x^3*y^2 - 6*X*k*t*x^2*y^2 - 3*X*k*t*y^4 + 2*X*k*x^4 - 2*X*k*x^3 - 6*X*k*x^2*y^2 + 2*X*k*x*y^2 - 6*X*l^2*x^3 + 3*X*l^2*x^2 - 18*X*l*t^2*x^3*y^2 + 9*X*l*t^2*x^2*y^2 + 6*X*l*t*x^2*y^2 - 6*X*l*t*x*y^2 + 11*X*l*x^4 - 13*X*l*x^3 + 3*X*l*x^2 - 2*X*l*x*y^2 + 3*X*l*y^2 + 9*X*t^3*x^2*y^4 + 27*X*t^2*x^4*y^2 - 18*X*t^2*x^3*y^2 - 6*X*t^2*x*y^4 - 8*X*t*x^3*y^2 + 6*X*t*x^2*y^2 + 3*X*t*y^4 - 3*X*x^5 + 11*X*x^4 - 6*X*x^3 - 3*X*x^2*y^2 - 2*X*x*y^2 - 3*Y^4*k*t^3*x^3 + 3*Y^4*k*t^2*x^2 - 3*Y^4*k*t*x + 3*Y^4*k + 3*Y^4*t^3*x^3 - 3*Y^4*t^2*x^2 + 3*Y^4*t*x - 3*Y^4 + 6*Y^3*k*t^3*x^3*y - 6*Y^3*k*t^2*x^2*y + 6*Y^3*k*t*x*y - 6*Y^3*k*y - 6*Y^3*t^3*x^3*y + 6*Y^3*t^2*x^2*y - 6*Y^3*t*x*y + 6*Y^3*y + 3*Y^2*k*l*t^2*x^3 + 2*Y^2*k*l*t*x^3 - 3*Y^2*k*l*t*x^2 - 2*Y^2*k*l*x^2 + 3*Y^2*k*l*x - 4*Y^2*k*t*x^4 + 2*Y^2*k*t*x^3 - 2*Y^2*k*x^2 + 6*Y^2*l*t^2*x^4 - 3*Y^2*l*t^2*x^3 - 2*Y^2*l*t*x^3 + 3*Y^2*l*t*x^2 + 2*Y^2*l*x^2 - 3*Y^2*l*x - 9*Y^2*t^2*x^5 + 6*Y^2*t^2*x^4 + 3*Y^2*t*x^4 - 2*Y^2*t*x^3 - 3*Y^2*x^3 + 2*Y^2*x^2 - 6*Y*k*l*t^2*x^3*y - 6*Y*k*l*t*x^3*y + 6*Y*k*l*t*x^2*y + 6*Y*k*l*x^2*y - 6*Y*k*l*x*y - 6*Y*k*t^3*x^3*y^3 + 6*Y*k*t^2*x^2*y^3 + 10*Y*k*t*x^4*y - 6*Y*k*t*x^3*y - 6*Y*k*t*x*y^3 - 6*Y*k*x^3*y + 6*Y*k*x^2*y + 6*Y*k*y^3 - 12*Y*l*t^2*x^4*y + 6*Y*l*t^2*x^3*y + 6*Y*l*t*x^3*y - 6*Y*l*t*x^2*y - 6*Y*l*x^2*y + 6*Y*l*x*y + 6*Y*t^3*x^3*y^3 + 18*Y*t^2*x^5*y - 12*Y*t^2*x^4*y - 6*Y*t^2*x^2*y^3 - 8*Y*t*x^4*y + 6*Y*t*x^3*y + 6*Y*t*x*y^3 + 6*Y*x^3*y - 6*Y*x^2*y - 6*Y*y^3 + k*l^2*x^3 + 3*k*l*t^2*x^3*y^2 + 4*k*l*t*x^3*y^2 - 3*k*l*t*x^2*y^2 - k*l*x^4 + k*l*x^3 - 4*k*l*x^2*y^2 + 3*k*l*x*y^2 + 3*k*t^3*x^3*y^4 - 3*k*t^2*x^2*y^4 - 6*k*t*x^4*y^2 + 4*k*t*x^3*y^2 + 3*k*t*x*y^4 + 6*k*x^3*y^2 - 4*k*x^2*y^2 - 3*k*y^4 + 2*l^2*x^4 - l^2*x^3 + 6*l*t^2*x^4*y^2 - 3*l*t^2*x^3*y^2 - 4*l*t*x^3*y^2 + 3*l*t*x^2*y^2 - 5*l*x^5 + 5*l*x^4 - l*x^3 + 4*l*x^2*y^2 - 3*l*x*y^2 - 3*t^3*x^3*y^4 - 9*t^2*x^5*y^2 + 6*t^2*x^4*y^2 + 3*t^2*x^2*y^4 + 5*t*x^4*y^2 - 4*t*x^3*y^2 - 3*t*x*y^4 + 3*x^6 - 5*x^5 + 2*x^4 - 3*x^3*y^2 + 4*x^2*y^2 + 3*y^4) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (X - x) ^ 4 * (w501625 ^ 2 - (w862646 ^ 3 - (1 + l) * w862646 ^ 2 + l * w862646)) = 0 := by
      subst w722886; subst hx3; subst hℓ
      linear_combination (-(-X + x)*(X^3 - 3*X^2*x + 2*X*l*x - X*l + 2*X*x + 2*Y*y - l*x^2 + x^3 - x^2 - y^2)) * ex + ((-X + x)*(X^3 - X^2*l - X^2 + 2*X*l*x - 3*X*x^2 + 2*X*x - Y^2 + 2*Y*y - l*x + x^3)) * w417174 + ((-X + x)*(-Y + y)*(X^4*Y*t - X^4*t*y - X^3*Y^3*t^3 + 3*X^3*Y^2*t^3*y - 3*X^3*Y*t^3*y^2 - 4*X^3*Y*t*x - 3*X^3*Y + X^3*t^3*y^3 + 4*X^3*t*x*y - X^3*y + 3*X^2*Y^3*t^3*x + X^2*Y^3*t^2 - 9*X^2*Y^2*t^3*x*y - X^2*Y^2*t^2*y + 2*X^2*Y*l*t*x - X^2*Y*l*t + 2*X^2*Y*l + 9*X^2*Y*t^3*x*y^2 - X^2*Y*t^2*y^2 + 3*X^2*Y*t*x^2 + 2*X^2*Y*t*x + 3*X^2*Y*x + 2*X^2*Y - 2*X^2*l*t*x*y + X^2*l*t*y - 3*X^2*t^3*x*y^3 + X^2*t^2*y^3 - 3*X^2*t*x^2*y - 2*X^2*t*x*y + 3*X^2*x*y - 3*X*Y^3*t^3*x^2 - 2*X*Y^3*t^2*x + X*Y^3*t + 9*X*Y^2*t^3*x^2*y + 2*X*Y^2*t^2*x*y - X*Y^2*t*y - 4*X*Y*l*t*x^2 + 2*X*Y*l*t*x - 2*X*Y*l*x - X*Y*l - 9*X*Y*t^3*x^2*y^2 + 2*X*Y*t^2*x*y^2 + 2*X*Y*t*x^3 - 4*X*Y*t*x^2 - X*Y*t*y^2 - 2*X*Y*x + 4*X*l*t*x^2*y - 2*X*l*t*x*y - 2*X*l*x*y + X*l*y + 3*X*t^3*x^2*y^3 - 2*X*t^2*x*y^3 - 2*X*t*x^3*y + 4*X*t*x^2*y + X*t*y^3 - 2*X*x*y + Y^3*t^3*x^3 + Y^3*t^2*x^2 - Y^3*t*x + Y^3 - 3*Y^2*t^3*x^3*y - Y^2*t^2*x^2*y + Y^2*t*x*y - Y^2*y + 2*Y*l*t*x^3 - Y*l*t*x^2 + Y*l*x + 3*Y*t^3*x^3*y^2 - Y*t^2*x^2*y^2 - 2*Y*t*x^4 + 2*Y*t*x^3 + Y*t*x*y^2 - Y*y^2 - 2*l*t*x^3*y + l*t*x^2*y + 2*l*x^2*y - l*x*y - t^3*x^3*y^3 + t^2*x^2*y^3 + 2*t*x^4*y - 2*t*x^3*y - t*x*y^3 - 2*x^3*y + 2*x^2*y + y^3)) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)

theorem w997479 (d : Derivation ℤ B B) (x y l t ℓ w838305 y2 : B)
    (ex : y ^ 2 = x ^ 3 - (1 + l) * x ^ 2 + l * x)
    (w368920 : (2 * y) * t = 1) (hdx : d x = 2 * y) (hdy : d y = 3 * x ^ 2 - 2 * (1 + l) * x + l)
    (hdl : d l = 0)
    (hℓ : ℓ = (3 * x ^ 2 - 2 * (1 + l) * x + l) * t) (hx2 : w838305 = ℓ ^ 2 + (1 + l) - x - x)
    (hy2 : y2 = -(ℓ * (w838305 - x) + y)) :
    d w838305 = 2 * 2 * y2 ∧ d y2 = 2 * (3 * w838305 ^ 2 - 2 * (1 + l) * w838305 + l) ∧
      y2 ^ 2 = w838305 ^ 3 - (1 + l) * w838305 ^ 2 + l * w838305 := by
  have hs : IsUnit (2 * y) := isUnit_iff_exists_inv.mpr ⟨_, w368920⟩
  have w563872 : d (2 * y) = 2 * (3 * x ^ 2 - 2 * (1 + l) * x + l) := by
    rw [two_mul, map_add, hdy]; ring
  have hdt : d t = -(t ^ 2) * (2 * (3 * x ^ 2 - 2 * (1 + l) * x + l)) := by
    rw [w492822 d (2 * y) t w368920, w563872]
  have w641150 : d (3 * x ^ 2 - 2 * (1 + l) * x + l) = (6 * x - 2 * (1 + l)) * (2 * y) := by
    have h3 : (3 : B) * x ^ 2 - 2 * (1 + l) * x + l = x * x + x * x + x * x - (x + x + l * x + l * x) + l := by ring
    rw [h3]
    simp only [map_add, map_sub, Derivation.leibniz, hdx, hdl, smul_eq_mul]; ring
  have w016899 : d ℓ = (6 * x - 2 * (1 + l)) * (2 * y) * t +
      (3 * x ^ 2 - 2 * (1 + l) * x + l) * (-(t ^ 2) * (2 * (3 * x ^ 2 - 2 * (1 + l) * x + l))) := by
    rw [hℓ, Derivation.leibniz, w641150, hdt, smul_eq_mul, smul_eq_mul]; ring
  have w455260 : d w838305 = 2 * ℓ * d ℓ - 2 * (2 * y) := by
    rw [hx2, map_sub, map_sub, map_add, map_add, pow_two, Derivation.leibniz, Derivation.map_one_eq_zero,
      hdl, hdx]; simp only [smul_eq_mul]; ring
  have w750396 : d y2 = -(d ℓ * (w838305 - x) + ℓ * (d w838305 - 2 * y) + (3 * x ^ 2 - 2 * (1 + l) * x + l)) := by
    rw [hy2, map_neg, map_add, Derivation.leibniz, map_sub, hdx, hdy, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · have key : (2 * y) ^ 2 * (d w838305 - 2 * 2 * y2) = 0 := by
      rw [w455260, w016899]
      subst hy2; subst hx2; subst hℓ
      linear_combination (16*t*y^2*(-l + 3*x - 1)*(-2*l*x + l + 3*x^2 - 2*x)) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (2 * y) ^ 3 * (d y2 - 2 * (3 * w838305 ^ 2 - 2 * (1 + l) * w838305 + l)) = 0 := by
      rw [w750396, w455260, w016899]
      subst hy2; subst hx2; subst hℓ
      linear_combination (-8*y^3*(-24*l^3*t^2*x^2 + 24*l^3*t^2*x - 6*l^3*t^2 + 144*l^2*t^2*x^3 - 180*l^2*t^2*x^2 + 66*l^2*t^2*x - 6*l^2*t^2 - 2*l^2 - 270*l*t^2*x^4 + 396*l*t^2*x^3 - 180*l*t^2*x^2 + 24*l*t^2*x + 18*l*x - 7*l + 162*t^2*x^5 - 270*t^2*x^4 + 144*t^2*x^3 - 24*t^2*x^2 - 27*x^2 + 18*x - 2)) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (2 * y) ^ 3 * (y2 ^ 2 - (w838305 ^ 3 - (1 + l) * w838305 ^ 2 + l * w838305)) = 0 := by
      subst hy2; subst hx2; subst hℓ
      linear_combination (8*y^3) * ex + (8*y^3*(-2*l*x + l + 3*x^2 - 2*x)*(4*l^2*t^2*x^2 - 4*l^2*t^2*x + l^2*t^2 - 12*l*t^2*x^3 + 14*l*t^2*x^2 - 4*l*t^2*x + l + 9*t^2*x^4 - 12*t^2*x^3 + 4*t^2*x^2 - 3*x + 1)) * w368920
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)

end w733392.L.w337289
