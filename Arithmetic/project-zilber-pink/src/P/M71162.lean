module
public import P.M18624

@[expose] public section

namespace w357961.v810778.Choice
open v795747 w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)

variable {k : w016332} {w824431 : w142268} {P : v037641} {g : w799138} (h : Choice k w824431 P g)
include h

theorem w802905 : 1 ≤ P.I₁ := by
  w194761 h
theorem w538570 : 0 + 3 ≤ 2 ^ P.I₁ := by
  w393568 h; w498814 h
theorem w179563 : 1 ≤ P.Co := by
  exact h.w857491.Co.lo.v585129
theorem w413218 : k.K * P.Co ≤ P.w767558 := by
  w393568 h; w498814 h
theorem w225275 : k.n₀ * (P.Co + P.w767558) ^ 3 ≤ P.no := by
  w393568 h; w498814 h
theorem w939991 : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.w857491.no]; exact pow_dvd_pow 2 (by w194761 h)
theorem w520180 : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  w393568 h; w498814 h
theorem w648305 : k.K * (P.Co + P.w767558) * P.no ≤ P.D₁ := by
  w393568 h; w498814 h
theorem w792949 : 1 ≤ P.γ₁ := by
  exact h.w857491.γ₁.lo.v585129
theorem w344252 : P.γ₁ ≤ 2 ^ P.I₁ := by
  w393568 h; w498814 h
theorem w973144 : 6561 + k.a * P.I₁ < 2 ^ P.w393528 := by
  w393568 h; w498814 h
theorem w843415 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  w393568 h; w498814 h
theorem w955852 : 6561 + k.a * P.I₁ + P.w393528 ≤ P.q₁ := by
  w194761 h
theorem w430817 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.w283887; w194761 h
theorem w116124 : P.l + 1 ≤ P.q₁ := by
  w194761 h
theorem w986534 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) ≤ P.y := by
  w393568 h; w498814 h
theorem w982174 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  w393568 h; w498814 h
theorem w780341 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  w393568 h; w498814 h
theorem w111038 :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * w553964 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.w741821 := by
  w393568 h; w498814 h
theorem w833510 : (w866349 k.K P.Co P.w767558 (P.l + 1)).w077896 P.w741821 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : w856118 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    w856118.v964276 (w856118.mul h.w857491.Co.lo (w856118.w476123 _)) h.w993781.K (by omega) (by w194761 h)
  have e₂ : w856118 (P.w767558 * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    w856118.v964276 (w856118.mul h.w857491.w767558.lo (w856118.w476123 _)) h.w993781.K (by omega) (by w194761 h)
  simp only [w049791.w077896, w866349]
  constructor <;> (w393568 h; w498814 h)
theorem w743707 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.w464435) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  w393568 h; w498814 h
theorem w223984 : 1 ≤ P.y := by
  exact h.w857491.y.lo.v585129
theorem w109557 : 0 < P.D₁ := by
  exact h.w857491.D₁.lo.v585129
theorem v634011 : P.D₁ ≤ P.D := by
  w393568 h; w498814 h
theorem v877585 : P.h ≤ P.w741821 := by
  w393568 h; w498814 h
theorem v549765 : P.w741821 ≤ P.w592014 := by
  w393568 h; w498814 h

theorem v596482 : 0 < P.q := by
  exact h.w857491.q.lo.v585129
theorem w079641 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  w393568 h; w498814 h
theorem w166225 : (P.H + 1) * P.π + P.w816339 * 2 + P.w342685 ≤ 2 ^ P.T := by
  w393568 h; w498814 h
theorem w285968 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.w392597 := by
  have hq : w938593 (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.w857491.q.up.w115411; w194761 h)
  w393568 h; w498814 h
theorem w924829 : P.w392597 ≤ (P.H + 1) * P.π := by
  w393568 h; w498814 h
theorem w568345 : P.H + 1 ≤ 2 ^ P.b := by
  w393568 h; w498814 h
theorem w180261 : P.b ≤ P.T := by
  w194761 h
theorem w744651 : 10 ^ 8 ≤ P.T := by
  w393568 h; w498814 h
theorem w747348 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  w393568 h; w498814 h
theorem w583709 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.w816339 * 2 ^ P.T) := by
  w393568 h; w498814 h
theorem w462446 : card (P.w935681 k) ≤ 2 ^ P.T := by
  w393568 h; w498814 h
theorem w810668 : (P.k₀ + k.e * P.I₁ + P.w816339 + P.w342685 + (P.H + 1) * (P.π + card P.w464435 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.w208006 k) + card (P.w935681 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.w393528 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.w972207 := by
  w393568 h; w498814 h
theorem w623347 : P.w972207 ≤ 2 ^ P.T := by
  w393568 h; w498814 h

end w357961.v810778.Choice
