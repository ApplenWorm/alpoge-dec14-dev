import P.M57971

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {B : Type} [CommRing B]
theorem w532390 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem w011468 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem w247274 (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem w809898 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem w670034 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t

structure w536022 (C : v479324 K t) (μ φ a δ : A) : Prop where
  w125023 : w915899 μ
  w162877 : w915899 φ
  ga : w354531 1 a
  w521924 : w354531 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : v479324 K t} {μ φ a δ : w321541 K t}
theorem v479324.w489787 (C : v479324 K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := w532390 μ u a d T h
  obtain ⟨r', hr'⟩ := w011468 μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem v479324.v558972 [IsAlgClosed K] (C : v479324 K t) (w125023 : w915899 μ) (h : o153732 (2 : A) ≤ o153732 (μ ^ 4)) (hz : o153732 (C.z - 1) ≤ o153732 μ)
    (hx : o153732 (C.x - T) ≤ o153732 μ) : ∃ φ a δ, w536022 C μ φ a δ := by
  have w507285 := C.w507285
  have w858857 := C.w858857
  obtain ⟨u, hu, w144888, -⟩ := (w125023.pow 4).v375454 h
  obtain ⟨φ, w162877, rfl⟩ := (w144888 (w915899.v284890 2)).v485831 (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := w125023.v375454 hz
  obtain ⟨d, hd, -, w113447⟩ := w125023.v375454 (w761099 hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.w489787 hu e1 e2
  obtain ⟨δ, rfl, -, w521924⟩ := w162877.v375454 (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (w267802 _) (by
    rw [← w627039, ← w627039, hr]; exact w597236 _ _))
  exact ⟨φ, a, δ, w125023, w162877, ga 1 (by gg), w521924 1 (w113447 1 (by gg)), e1, e2, hu⟩
namespace w536022
variable (N : w536022 C μ φ a δ)
include N
theorem w310890 : μ ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using N.two)
theorem w425015 : φ ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using N.two)
theorem w098123 : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.w489787 N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.w425015) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : o153732 f < o153732 g) : o153732 (μ ^ n * f) < o153732 (μ ^ n * g) := by
  rw [(N.w125023.pow n).w922447, (N.w125023.pow n).w922447]
  exact mul_lt_mul_of_pos_left h (w949011 (pow_ne_zero n N.w310890))
theorem v306299 (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => w354531 q.1 q.2) (w283166 : w915899 π)
    (h1 : o153732 (φ ^ 8 * μ ^ 2) < o153732 π) (g₀ : w354531 3 y₀) (g₁ : w354531 3 y₁)
    (h : o153732 ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < o153732 π) :
    ∃ R : v035323 K t, R.v753664 L ∧ ∃ y y', R.w767388 3 y ∧ R.w767388 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have w125023 := N.w125023
  obtain ⟨r, hr⟩ := w532390 μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.w247121 L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg o153732 N.two).le.trans (w597236 _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact w597236 _ _) (by rw [N.hx, add_sub_cancel_left]; exact w597236 _ _)
    ((congrArg o153732 e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg o153732 (by rw [w586492, hr, e]; ring)).trans_lt (N.up 4 (w155057 h ((w597236 _ (r * C.p)).trans_lt h1)))
theorem w202979 {π s y y' : A} (w283166 : w915899 π) (h1 : o153732 (φ ^ 16 * μ ^ 2) < o153732 π) (hy : w354531 3 y) (hy' : w354531 3 y')
    (h : o153732 ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < o153732 π) :
    ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have w125023 := N.w125023
  obtain ⟨r, hr⟩ := w247274 μ _ a N.two
  rw [← N.hz] at hr
  refine C.w202979 (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg o153732 (by rw [hr]; ring)).trans_lt (N.up 8 (w155057 h ((w597236 _ (r * C.p)).trans_lt h1)))
end w536022

end w439130.w208215
