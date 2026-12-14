module

public import P.M20256

@[expose] public section

namespace w387988

open PowerSeries

private def w946571 {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ w188269 : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * w188269) * ((u₀ - q₁ * w188269) * u₀ - u₁ * (-q₀ * w188269)) -
    (u₁ - q₂ * w188269) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * w188269) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * w188269)) +
    w188269 * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * w188269) * (-q₀ * w188269) -
      (u₀ - q₁ * w188269) * (-q₀ * u₁ + q₀ * q₂ * w188269))

private theorem w928942 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ w188269 : R) :
    f (w946571 q₀ q₁ q₂ u₀ u₁ w188269) =
      w946571 (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f w188269) := by
  simp only [w946571, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem w400321 {R : Type*} [CommRing R] (u₀ u₁ w188269 : R) :
    w946571 0 0 0 u₀ u₁ w188269 = u₀ ^ 3 := by
  simp only [w946571]; ring

private theorem w952213 {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ w188269 : R)
    (h₂ : c * (d₁ + d₂ + d₃) - w188269 * l' * (t₁ + t₂ + t₃) - (w188269 * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      w188269 * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - w188269 * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    w946571 (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ w188269 *
      (c * (d₁ * (u₀ + u₁ * t₂ + w188269 * t₂ ^ 2) * (u₀ + u₁ * t₃ + w188269 * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + w188269 * t₁ ^ 2) * (u₀ + u₁ * t₃ + w188269 * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + w188269 * t₁ ^ 2) * (u₀ + u₁ * t₂ + w188269 * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + w188269 * t₁ ^ 2) * (u₀ + u₁ * t₂ + w188269 * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + w188269 * t₃ ^ 2) with hres
  simp only [w946571]
  linear_combination
    (res * ((u₀ - q₁ * w188269) * u₀ - u₁ * (-q₀ * w188269))) * h₂ +
    (res * -((u₁ - q₂ * w188269) * u₀ - w188269 * (-q₀ * w188269))) * h₁ +
    (res * ((u₁ - q₂ * w188269) * u₁ - w188269 * (u₀ - q₁ * w188269))) * h₀

private theorem w708509 {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem w082844 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem w267913 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem w449795 {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem w865441 {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem w451097 : w469039 := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, w308160, hPl, hQl, w285604, hV₂, hV₁, w846249⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have w143865 : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, w308160] using h.symm
  obtain ⟨u₀, w407711⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨w188269, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      w735418 W R = u₀ + u₁ * R.1 + w188269 * R.1 ^ 2 := by
    intro R hR
    rw [w735418, hR, w407711, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, w455211 W R → IsUnit (w735418 W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [w735418, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [w308160]
  have w557112 : IsUnit (w946571 (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ w188269) := by
    rw [isUnit_iff_constantCoeff, w928942]
    simp [hP.1, hQ.1, hS.1, w407711, w143865, w400321]
  have w700309 := congrArg (fun f => derivative f) hV₂
  have w012238 := congrArg (fun f => derivative f) hV₁
  have w453823 := congrArg (fun f => derivative f) w846249
  simp only [w708509, w082844, w267913, map_add, map_sub, map_neg,
    derivative_C, w449795, w865441, derivative_one] at w700309 w012238 w453823
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      w188269 * derivative l * (P.1 + Q.1 + S.1) - (w188269 * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination w700309
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + w188269 * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, w407711, hu₁, hu₂]; linear_combination w012238
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - w188269 * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, w407711, hu₂]; linear_combination w453823
  have hsum := w952213 P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ w188269 h₂ h₁ h₀
  rw [w557112.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have w577635 := hunit P hP
  have w659561 := hunit Q hQ
  rw [hU P hPl] at w577635
  rw [hU Q hQl] at w659561
  rw [hU S w285604]
  apply (w577635.mul w659561).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + w188269 * Q.1 ^ 2) * (u₀ + u₁ * S.1 + w188269 * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + w188269 * P.1 ^ 2) * (u₀ + u₁ * S.1 + w188269 * S.1 ^ 2)) * e₂ - hsum

end w387988
