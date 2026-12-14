import P.M36865
import P.M13298
import P.M22436

namespace w439130.w208215
section
variable {B : Type} [CommRing B] {al p q k l r s a c t y m f g : B} (h2 : al ^ 4 = 2)
  (ha : a ^ 2 + k * t ^ 2 - al * p * c = al ^ 2 * r) (hc : c ^ 2 + l - al * q * (a * t) = al ^ 2 * s)
include h2 ha hc
theorem w756668 (hM : p ^ 2 * q ^ 2 - k * l = y * m) (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) : ∃ W V,
    a * c ^ 9 = al ^ 6 * y * (a * c * (-5*l*q^2 * m * t ^ 4 + f * (3*l^2*q^2*t^2 + q^4*t^4*r) +
      g * (5*p^2*q^4*t^4 + s^3 + 3*l^2*s)) + al * W) + al ^ 13 * V +
      (t ^ 7 * (a*al^4*c*k^2*q^4*t - 3*al^7*c*k*p^2*q^5 + 2*al^6*k^2*p*q^5*t^2 - 4*al^3*c*k^2*l*q^3) +
      (-10*a*al^3*l^3*p*q^2*t^2 + a*c*l^4 + 4*al^2*l^4*p*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = al*(-a*c*k*q^4*t^6 + al*(-5*a*l*p*q^4*t^4 + al*(3*a*c*q^2*s^2*t^2 + al*(5*a*p*q^4*s*t^4 +
      al*(-3*a*c*l*q^2*s*t^2 + al*(al*(al*(-al^2*c*k*q^3*s*t^5 + q*(c*s^3*t + q^2*(c*k*l*t^5 +
      c*r*s*t^3))) + p*q^3*(-k*q^2*t^7 - 7*l*s*t^3)) + q*(-c*l*q^2*r*t^3 - 3*c*l*s^2*t)) + p*q^3*(q^2*r*t^5 +
      7*s^2*t^3)) + 3*c*l^2*q*s*t)) - c*l^3*q*t) + 7*l^2*p*q^3*t^3) + 3*c*p^2*q^5*t^5 := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v, v = 15*a*l^2*p*q^2*t^2 + al*(-3*a*c*k*q^2*s*t^4 - a*c*l^3 + al*(al*(3*a*c*k*l*q^2*t^4 + al*(al*(-a*c*l*s^2 +
      al*(al^3*(al^2*(-al^4*l*p*q*s^2*t - l^3*p*q*t) + p*q*s*(3*l^2*t + s^2*t)) - c*k*q*s^2*t^3 -
      5*c*l*p^2*q^3*t^3) + 7*k*l*p*q^3*t^5) + p*(5*a*q^2*s^2*t^2 + 5*c*p*q^3*s*t^3) + q*(c*k^2*q^2*t^7 +
      3*c*k*l*s*t^3)) - 7*k*p*q^3*s*t^5) - 3*c*k*l^2*q*t^3 + p*q^2*(-5*a*k*q^2*t^6 - 15*a*l*s*t^2)) +
      p^3*q^5*t^5) := ⟨_, rfl⟩
  refine ⟨f * u + g * v + m * (al*(al*(a*p*q^4*t^6 + 5*c*l^2*q*t^3) - l*p*q^3*t^5)),
    3*a*k*l*p*q^4*t^6 + al^5*(-a*c*k*l^2*q^2*t^4 - al^2*k*l^2*p*q^3*t^5) + 3*c*k*l^3*q*t^3, ?_⟩
  linear_combination w889322.w411356 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 9 * r * hu - al ^ 9 * s * w573381 +
    al ^ 6 * (a * c * (3*l^2*q^2*t^2 + q^4*t^4*r) + al * u) * hr +
    al ^ 6 * (a * c * (5*p^2*q^4*t^4 + s^3 + 3*l^2*s) + al * v) * hs +
    (al*(-10*a*al*c*l*q^2*t^4 + 4*a*p*q^4*t^6 + 20*c*l^2*q*t^3) - 4*l*p*q^3*t^5) * hM +
    (al*(al*(2*a*c*l^3*s - 5*a*c*l*p^2*q^4*t^4 + a*c*q^2*t^4*(5*(y*m)*l + 8*k*l^2) + al*(al*(-3*a*c*l^2*s^2 +
      al*(al*(al*(al*(al*(al*(a*c*l*s^3 + al*(al*(al*(al*(a*c*k*l^2*q^2*t^4 + al*(al*(al^4*l*p*q*s^3*t +
      p*q*(k*l^2*q^2*t^5 + s*(l^3*t + 2*l*s^2*t))) + c*k*q^3*r*s*t^5) + p*q*s^2*(-3*l^2*t - s^2*t)) +
      q*(-c*r*s^3*t + q^2*r*(-c*k*l*t^5 - c*r*s*t^3))) + p*q*(q^2*(2*k*l^2*t^5 + k*q^2*r*t^7 +
      7*l*r*s*t^3) + s*(2*l^3*t + 4*l*s^2*t))) + 5*c*l*p^2*q^3*s*t^3 + q*(c*k*s^3*t^3 + 3*c*l*r*s^2*t +
      q^2*r*(2*c*k*s*t^5 + c*l*r*t^3))) + p*q*(q^2*(-7*k*l*s*t^5 - q^2*r^2*t^5 - 7*r*s^2*t^3) +
      s^2*(-6*l^2*t - 2*s^2*t)) + q^2*(2*a*c*k*l^2*t^4 + 3*a*c*l*r*s*t^2)) + p*(-5*c*p*q^3*s^2*t^3 +
      q^2*(-5*a*s^3*t^2 + q^2*(-3*a*k*l*t^6 - 5*a*r*s*t^4))) + q*(-3*c*k*l^3*t^3 - 3*c*k*l*s^2*t^3 +
      q^2*(-c*k^2*s*t^7 + r*(-2*c*k*l*t^5 - 2*c*r*s*t^3)) + r*s*(-3*c*l^2*t - 2*c*s^2*t))) + p*q*(q^2*(4*k*l^2*t^5 +
      2*k*q^2*r*t^7 + 7*k*s^2*t^5 + 14*l*r*s*t^3) + s*(4*l^3*t + 8*l*s^2*t)) + q^2*(-3*a*c*k*l*s*t^4 -
      3*a*c*r*s^2*t^2)) + p*(10*c*l*p*q^3*s*t^3 + q^2*(15*a*l*s^2*t^2 + q^2*(5*a*k*s*t^6 + 5*a*l*r*t^4))) +
      q*(q^2*r*(4*c*k*s*t^5 + 2*c*l*r*t^3) + r*(c*l^3*t + 6*c*l*s^2*t) + s*(3*c*k*l^2*t^3 + 2*c*k*s^2*t^3))) +
      p*q*(-12*l^2*s^2*t + q^2*(-14*k*l*s*t^5 - 7*l^2*r*t^3)) + q^2*(4*a*c*k*l^2*t^4 + a*c*k*q^2*r*t^6 +
      3*a*c*k*s^2*t^4 + 6*a*c*l*r*s*t^2) + s*(a*c*l^3 + 2*a*c*l*s^2)) + p*(a*p^2*q^6*t^6 + q^2*(-15*a*l^2*s*t^2 +
      a*q^2*t^6*(-(y*m) - 6*k*l))) + q*(-6*c*k*l*s^2*t^3 - 6*c*l^2*r*s*t + c*t^3*(-5*(y*m)*l^2 -
      6*k*l^3) + q^2*(-2*c*k^2*s*t^7 - 4*c*k*l*r*t^5))) + p*(-l*p^2*q^5*t^5 + q*(8*l^3*s*t + q^2*t^5*((y*m)*l +
      8*k*l^2))) + q^2*(-6*a*c*k*l*s*t^4 - 3*a*c*l^2*r*t^2)) + q*(6*c*k*l^2*s*t^3 + 2*c*l^3*r*t))) +
      c*q*t^3*(-10*(y*m)*l^2 - 12*k*l^3) + p*(a*q^4*t^6*(-2*(y*m) - 2*k*l) + p*(2*a*p*q^6*t^6 +
      10*c*l^2*q^3*t^3))) + p*(-2*l*p^2*q^5*t^5 + q^3*t^5*(2*(y*m)*l + 2*k*l^2))) * h2
theorem w078549 (hM : p ^ 2 * q ^ 2 - k * l = y * m) (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) : ∃ W V,
    a ^ 9 * c = al ^ 6 * y * (a * c * (-5*k*p^2 * m * t ^ 4 + f * (5*p^4*q^2*t^2 + r^3 + 3*k^2*t^4*r) +
      g * (3*k^2*p^2*t^4 + p^4*s)) + al * W) + al ^ 13 * V +
      (t ^ 7 * (a*c*k^4*t - 10*al^3*c*k^3*p^2*q + 4*al^2*k^4*p*q*t^2) +
      (-3*a*al^7*l*p^5*q^2*t^2 + a*al^4*c*l^2*p^4 - 4*a*al^3*k*l^2*p^3*t^2 + 2*al^6*l^2*p^5*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = al*(-a*c*k^3*t^6 + al*(al*(al*(al*(-a*c*k*r^2*t^2 + al*(al*(al*(al*(al*(-a*l*p^3*s + al*(-al^4*k*p*q*r^2*t^3 -
      k^3*p*q*t^7)) + p*q*r*(3*k^2*t^5 + r^2*t)) + p*(a*p^2*s^2 + a*r^2*s)) - 7*k*p^3*q*s*t^3) +
      p*(-5*a*k*p^2*q^2*t^4 + r*(-3*a*k*s*t^2 - a*l*r))) + p^2*(-3*a*c*k*s*t^2 + p*q*(7*k*l*t^3 +
      7*r*s*t))) + p*(3*a*k^2*s*t^4 + 3*a*k*l*r*t^2 + p*(5*c*q*r^2*t + p*(a*l^2 + 5*a*q^2*r*t^2 +
      5*c*p*q*s*t)))) + p^2*(3*a*c*k*l*t^2 + 3*a*c*r*s - 7*l*p*q*r*t)) + p*(-3*a*k^2*l*t^4 + p*(-15*c*k*q*r*t^3 -
      5*c*l*p^2*q*t))) + p^2*(-3*a*c*l*r + p^3*q^3*t^3)) + 15*c*k^2*p^2*q*t^5 := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v, v = 3*a*p^5*q^2*t^2 + al*(al*(al^3*(al*(-a*k*p^3*s*t^2 + al*(a*al*k*l*p^3*t^2 - l*p^5*q*t)) +
      p^5*q*s*t) + p*(-a*k^3*t^6 - 5*c*k*p^3*q*t^3)) + p^3*(-a*c*l*p + 7*k^2*q*t^5)) := ⟨_, rfl⟩
  refine ⟨f * u + g * v + m * (al*(al*p*(5*a*k^2*t^6 + c*p^3*q*t^3) - k*p^3*q*t^5)),
    al^5*(-a*c*k^2*l*p^2*t^4 - al^2*k^2*l*p^3*q*t^5) + p*(3*a*k^3*l*t^6 + 3*c*k*l*p^3*q*t^3), ?_⟩
  linear_combination w889322.w121536 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 9 * r * hu - al ^ 9 * s * w573381 +
    al ^ 6 * (a * c * (5*p^4*q^2*t^2 + r^3 + 3*k^2*t^4*r) + al * u) * hr +
    al ^ 6 * (a * c * (3*k^2*p^2*t^4 + p^4*s) + al * v) * hs +
    (al*(-10*a*al*c*k*p^2*t^4 + p*(20*a*k^2*t^6 + 4*c*p^3*q*t^3)) - 4*k*p^3*q*t^5) * hM +
    (al*(al*(2*a*c*k^3*r*t^6 + al*(al*(-3*a*c*k^2*r^2*t^4 + al*(al*(al*(al*(al*(al*(a*c*k*r^3*t^2 +
      al*(al*(al*(al*(al*(a*l*p^3*r*s + al*(al^4*k*p*q*r^3*t^3 + p*(k^2*l*p^2*q*t^5 + q*r*(k^3*t^7 +
      2*k*r^2*t^3)))) + p*(a*c*k^2*l*p*t^4 + q*r^2*(-3*k^2*t^5 - r^2*t))) + p*(-a*r^3*s + p^2*(-a*k*l*s*t^2 -
      a*r*s^2))) + p*(p^2*(l*p^2*q*s*t + q*(2*k^2*l*t^5 + 7*k*r*s*t^3)) + q*r*(2*k^3*t^7 + 4*k*r^2*t^3))) +
      p*(p^2*(5*a*k*q^2*r*t^4 + a*k*s^2*t^2 + 2*a*l*r*s) + r^2*(3*a*k*s*t^2 + a*l*r))) + p*(p*(2*a*c*k^2*l*t^4 +
      3*a*c*k*r*s*t^2 + p*(-p^2*q*s^2*t + q*r*(-7*k*l*t^3 - 7*r*s*t))) + q*r^2*(-6*k^2*t^5 - 2*r^2*t))) +
      p*(-3*a*k^3*l*t^6 + p*(-5*c*q*r^3*t + p*(-2*a*k*l*s*t^2 - 5*a*q^2*r^2*t^2 + p*q*(-3*c*k*l*t^3 -
      5*c*r*s*t) + r*(-a*l^2 - 2*a*s^2))) + r*(-3*a*k^2*s*t^4 + r*(-3*a*k*l*t^2 - 2*a*r*s)))) +
      p*(p*(p*(2*l*p^2*q*s*t + q*(4*k^2*l*t^5 + r*(14*k*s*t^3 + 7*l*r*t))) + r*(-3*a*c*k*l*t^2 -
      3*a*c*r*s)) + q*r*(4*k^3*t^7 + 8*k*r^2*t^3))) + p*(a*k^3*s*t^6 + p*(15*c*k*q*r^2*t^3 + p*(10*a*k*q^2*r*t^4 +
      2*a*k*s^2*t^2 + 4*a*l*r*s + p*q*(5*c*k*s*t^3 + 5*c*l*r*t))) + r*(3*a*k^2*l*t^4 + r*(6*a*k*s*t^2 +
      2*a*l*r)))) + p*(-12*k^2*q*r^2*t^5 + p*(4*a*c*k^2*l*t^4 + p*(a*c*l*p*s + q*(-7*k^2*s*t^5 -
      14*k*l*r*t^3)) + r*(6*a*c*k*s*t^2 + 3*a*c*l*r))) + r*(a*c*k^3*t^6 + 2*a*c*k*r^2*t^2)) +
      p*(a*k^2*t^6*(-5*(y*m) - 6*k*l) + p*(-15*c*k^2*q*r*t^5 + p*(-4*a*k*l*s*t^2 - 2*a*l^2*r +
      p*(c*p^2*q^3*t^3 + c*q*t^3*(-(y*m) - 6*k*l)))) + r*(-6*a*k^2*s*t^4 - 6*a*k*l*r*t^2))) +
      p*(8*k^3*q*r*t^7 + p*(-3*a*c*k^2*s*t^4 - 6*a*c*k*l*r*t^2 + p*(-k*p^2*q^3*t^5 + k*q*t^5*((y*m) +
      8*k*l))))) + p*(2*a*k^3*s*t^6 + 6*a*k^2*l*r*t^4)) + p^2*(-5*a*c*k*p^2*q^2*t^4 + a*c*k*t^4*(5*(y*m) +
      8*k*l))) + p*(a*k^2*t^6*(-10*(y*m) - 12*k*l) + p^2*(10*a*k^2*q^2*t^6 + p*(2*c*p^2*q^3*t^3 +
      c*q*t^3*(-2*(y*m) - 2*k*l))))) + p^3*(-2*k*p^2*q^3*t^5 + k*q*t^5*(2*(y*m) + 2*k*l))) * h2
theorem w397136 (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ W,
    t ^ 4 * (a ^ 5 * c) - a * c ^ 5 = al ^ 2 * y * (a * c * (m * t ^ 4 +
      f * (p ^ 2 * t ^ 4 * s - q ^ 2 * t ^ 2 * r + t ^ 4 * r ^ 2 - s ^ 2)) + al * W) +
      (t ^ 7 * (a*c*k^2*t - 3*al^3*c*k*p^2*q + 2*al^2*k^2*p*q*t^2) + (3*a*al^3*l*p*q^2*t^2 - a*c*l^2 - 2*al^2*l^2*p*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = r * (al*(-a*c*k*t^6 + al*(-a*l*p*t^4 + al^2*(a*p*s*t^4 + al*(-al^2*k*p*q*t^7 + p*q*r*t^5) - c*q*s*t) +
      c*l*q*t) - p*q^3*t^3) + 3*c*p^2*q*t^5) +
    s * (-3*a*p*q^2*t^2 + al*(a*c*l + al*(-a*k*p*t^6 + al^3*(al^2*l*p*q*t - p*q*s*t) + c*k*q*t^3) +
      p^3*q*t^5)) +
    (a*k*l*p*t^6 + a*p^3*q^2*t^6 - c*k*l*q*t^3 - c*p^2*q^3*t^3) := ⟨_, rfl⟩
  refine ⟨al * p * q * m * t ^ 5 + f * u, ?_⟩
  linear_combination w889322.w374518 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 5 * hu +
    al ^ 2 * (a * c * (p ^ 2 * t ^ 4 * s - q ^ 2 * t ^ 2 * r + t ^ 4 * r ^ 2 - s ^ 2) + al * u) * hr +
    al ^ 2 * (a * c * t ^ 4 + al ^ 2 * p * q * t ^ 5) * hM +
    (al*(-a*k*l*p*t^6 + al*(a*c*k*r*t^6 - a*c*l*s + al*(al*(al*(-a*p*r*s*t^4 + al*(al^2*p*q*(k*r*t^7 -
      l*s*t) + p*q*(-r^2*t^5 + s^2*t)) + c*q*r*s*t) + p*q*(2*k*r*t^7 - 2*l*s*t)) + p*(a*k*s*t^6 +
      a*l*r*t^4) + q*(-c*k*s*t^3 - c*l*r*t))) + c*k*l*q*t^3)) * h2
end

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ} {t : κ} (ht : t ∉ G.C)
include ht
theorem w145165 {c y y' z z' : κ} (hc : c ∈ G.C) (hy : G.H t 3 y) (hy' : G.H t 3 y') (hz : G.H t 3 z) (hz' : G.H t 3 z')
    (e : t ^ 7 * z + c * t ^ 5 + z' = t ^ 7 * y + y') : c = 0 ∧ y = z ∧ y' = z' := by
  have h := w166225 (x := c * t) (y := y + z) (y' := y' + z') ht (by hh) (by hh) (by hh) (by c2 G.two, e)
  have h0 := (mul_eq_zero.1 h).resolve_right (w108912 ht)
  have h1 : y + z = 0 := v665726 (k := 3) (j := 3) (y := y' + z') ht (w139014 7) (by hh) (by hh)
    (by c2 G.two, e + t ^ 5 * h0) (by decide)
  exact ⟨h0, by c2 G.two, h1, by c2 G.two, e + t ^ 5 * h0 + t ^ 7 * h1⟩
theorem w664248 {y y' : κ} (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 5 = t ^ 7 * y + y') : False :=
  w108912 ht (w166225 ht (H.v594492.mono one_le_two) hy hy' (by linear_combination e))
theorem w685046 {S f g m d u u' v v' y y' : κ} (hS : S ^ 2 = t) (hf : G.H t 2 f) (hg : G.H t 2 g) (hm : m ∈ G.C)
    (hd : d ∈ G.C) (hu : G.H t 3 u) (hu' : G.H t 3 u') (w573381 : G.H t 3 v) (hv' : G.H t 3 v') (hy : G.H t 3 y)
    (hy' : G.H t 3 y')
    (e1 : t * ((m ^ 4 + d) * t ^ 4 + f * (t ^ 2 + t ^ 4 * f) + g * (t ^ 4 + g ^ 3 + g)) = t ^ 7 * u + u')
    (e2 : t * ((m ^ 4 + d) * t ^ 4 + f * (t ^ 2 + f ^ 3 + t ^ 4 * f) + g * (t ^ 4 + g)) = t ^ 7 * v + v')
    (w694113 : t * (d * t ^ 4 + (t ^ 4 * g + t ^ 2 * f + t ^ 4 * f ^ 2 + g ^ 2)) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ a ∈ G.C, ∃ b ∈ G.C, f = j * t ^ 2 + b ∧ g = a * t ^ 2 + (j + d + a ^ 2 + b ^ 2) ∧
      a ^ 2 ^ 1 = y ^ 2 + t ^ 2 * (v + y) ∧ a ^ 2 ^ 2 * t ^ 9 = t * g ^ 4 + (u' + y') ∧
      b ^ 2 ^ 2 = f ^ 4 + t ^ 6 * (v + y) ∧ b ^ 2 ^ 1 * t ^ 6 = y' ^ 2 + t * (u' + y') := by
  have two := G.two
  have w747348 : (f + m * t) ^ 4 * t = t ^ 7 * (v + y) + (v' + y') := by c2 two, e2 + w694113
  have w583709 : (g + m * t) ^ 4 * t = t ^ 7 * (u + y) + (u' + y') := by c2 two, e1 + w694113
  obtain ⟨j, hj, i, hi, a, ha, b, hb, rfl, rfl⟩ := w082445 ht hS hf hg hm hm hd (w573381.add hy) (hv'.add hy') (hu.add hy)
    (hu'.add hy') hy hy' w747348 w583709 (by linear_combination w694113)
  obtain ⟨-, c1, -⟩ := w145165 (z := j ^ 4 * t ^ 2) (z' := b ^ 4 * t) ht (pow_mem hm 4) (w573381.add hy) (hv'.add hy') (by hh)
    (by hh) (by c2 two, w747348)
  obtain ⟨-, -, w915672⟩ := w145165 (z := a ^ 4 * t ^ 2) (z' := i ^ 4 * t) ht (pow_mem hm 4) (hu.add hy) (hu'.add hy') (by hh)
    (by hh) (by c2 two, w583709)
  obtain ⟨w905775, w383179, w550517⟩ := w145165 (z := a + j ^ 2 * t ^ 2) (z' := b * t ^ 3 + i ^ 2 * t) ht
    (add_mem (add_mem (add_mem (add_mem hi hj) hd) (pow_mem ha 2)) (pow_mem hb 2)) hy hy' (by hh) (by hh) (by c2 two, w694113)
  refine ⟨j, hj, a, ha, b, hb, rfl, by c2 two, w905775, ?_, ?_, ?_, ?_⟩
  · rw [c1, w383179]; c2 two, two
  · rw [w915672]; c2 two, two
  · rw [c1]; c2 two, two
  · rw [w915672, w550517]; c2 two, two
theorem w359037 {f g m u u' : κ} (hf : G.H t 2 f) (hg : G.H t 2 g) (hm : m ∈ G.C) (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e : t ^ 3 * (m * t ^ 2 + f + t ^ 2 * g) = t ^ 7 * u + u') : ∃ j ∈ G.C, ∃ a ∈ G.C, ∃ b ∈ G.C,
      f = j * t ^ 2 + b ∧ g = a * t ^ 2 + (j + m) ∧ u = a ∧ u' = b * t ^ 3 := by
  obtain ⟨j, hj, a, ha, b, hb, rfl, rfl⟩ := w618101 hf hg hm hu hu' e
  exact ⟨j, hj, a, ha, b, hb, rfl, rfl, (w145165 (z := a) (z' := b * t ^ 3) ht (zero_mem _) hu hu' (by hh) (by hh)
    (by c2 G.two, e)).2⟩
end w265480
end w439130.w208215
