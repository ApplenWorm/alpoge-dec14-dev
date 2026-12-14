import P.M21349

noncomputable section
namespace w403962.w897473
open Polynomial

section
variable {K : Type} [Field K]

private theorem w249395 (u : K[X][X]) (n : ℕ) :
    (w950630 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [w950630, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem w837067 (u v : K[X][X]) : w950630 (u - v) = w950630 u - w950630 v :=
  Polynomial.ext fun n => by simp only [w249395, coeff_sub, derivative_sub]

private theorem w216010 (u v : K[X][X]) : w950630 (u * v) = w950630 u * v + u * w950630 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, w249395, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem w254687 (G u v : K[X][X]) :
    w780761 G (u - v) = w780761 G u - w780761 G v := by
  simp only [w780761, w837067, derivative_sub]; ring

private theorem w953184 (G u v : K[X][X]) :
    w780761 G (u * v) = w780761 G u * v + u * w780761 G v := by
  simp only [w780761, w216010, derivative_mul]; ring

private theorem w545394 (G : K[X][X]) : w780761 G G = 0 := by
  simp only [w780761]; ring

private theorem w524457 (G u : K[X][X]) (n : ℕ) :
    w780761 G (u ^ n) = n * u ^ (n - 1) * w780761 G u := by
  induction n with
  | zero =>
    have h : w950630 (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [w249395, coeff_one]; split_ifs <;> simp
    simp [w780761, h]
  | succ n ih =>
    rw [pow_succ, w953184, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem w241196 (p : ℕ) [CharP K p] (G u : K[X][X]) :
    w780761 G (u ^ p) = 0 := by
  rw [w524457, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem w952953 {G x : K[X][X]} (h : G ∣ x) : G ∣ w780761 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [w953184, w545394, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem w660772.w780761 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : w193718 p a N G b c Δ) {q qs w020806 R R' : K[X][X]}
    (h : w660772 p G b c Δ q qs w020806 R R') :
    w660772 p G b c Δ
      (w780761 G q - derivative G * w556010 p * w020806 + w950630 G * X ^ (p - 1) * qs)
      (w780761 G qs) (w780761 G w020806)
      (w780761 G R - derivative G * w556010 p * R') (w780761 G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : w897473.w780761 G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact w241196 p G _
  have hb := w241196 p G b
  have w112793 := w241196 p G (w950630 G)
  have hc : w897473.w780761 G c =
      derivative G * w950630 G ^ p * w556010 p - w950630 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [w897473.w780761, hA.w023261, hA.w323688]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.w577594 (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (w897473.w780761 G q - derivative G * w556010 p * w020806 +
          w950630 G * X ^ (p - 1) * qs) - b ^ p * c * w897473.w780761 G qs -
          (w897473.w780761 G R - derivative G * w556010 p * R') =
        w897473.w780761 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * w556010 p * (C (Δ ^ p) * w020806 - b ^ p * w950630 G ^ p * qs - R') +
          w950630 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [w254687, w953184, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (w952953 h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert w952953 h₂ using 1
    simp only [w254687, w953184, hΔ, hb, w112793]; ring

theorem w660772.v731108 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs w020806 R R' : K[X][X]} (w : K[X][X]) (h : w660772 p G b c Δ q qs w020806 R R') :
    w660772 p G b c Δ (w * q) (w * qs) (w * w020806) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem w660772.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs w020806 R R' q₂ w745234 w552711 R₂ R₂' : K[X][X]} (h : w660772 p G b c Δ q qs w020806 R R')
    (h₂ : w660772 p G b c Δ q₂ w745234 w552711 R₂ R₂') :
    w660772 p G b c Δ (q + q₂) (qs + w745234) (w020806 + w552711) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem w847891 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    w660772 p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end w403962.w897473
