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

theorem v699322 : 1 ≤ P.C₀ := h.w857491.C₀.lo.v585129
theorem w838305 : 32 * (w824431.x + 1 + 1) * (P.C₀ + w824431.β) ≤ P.C₀' := by
  w393568 h
  w498814 h
theorem w862646 : w824431.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  w393568 h
  w498814 h
theorem w023185 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  w393568 h
  w498814 h
theorem w330657 : 0 < P.n := h.w857491.n.lo.v585129
theorem w291764 : P.n ≤ P.T := by
  w393568 h
  w498814 h
theorem w252284 : 256 * w824431.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  w393568 h
  w498814 h
theorem w736149 : 512 * w824431.C ^ 2 ≤ P.C₀ := by
  w393568 h
  w498814 h
theorem w023526 : 256 * w824431.C ^ 2 * (w824431.x + 2) * (P.C₀ + w824431.β) ≤ P.C₀' := by
  w393568 h
  w498814 h
theorem w605161 : (P.C₀ + P.C₀' + w824431.β) * P.n ≤ P.D := by
  w393568 h
  w498814 h
theorem w083317 : (P.T + P.T + P.T) ^ w824431.C₂ ≤ 2 ^ (P.l + 1) := w741303 (h.w482393.pow _) (.w476123 _) (by rw [h.lin.l]; omega)
theorem w529538 : (card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685)))) * 2 ^ (P.l + 1) ≤ P.v := by
  w393568 h
  w498814 h
theorem w566908 : 2 ^ (3 * P.T / 4 + w824431.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.w283887
  exact w741303 ((w938593.w476123 _).mul (.w476123 _)) h.w857491.v.lo (by w194761 h)
theorem w324637 : w824431.C₂ * P.v₀ ≤ P.v := by
  w393568 h
  w498814 h
theorem w320195 : w824431.C₂ * P.v ≤ 2 ^ P.T := by
  w393568 h
  w498814 h
theorem w606293 : (P.T + P.T + P.T) ^ w824431.C₂ ≤ P.w188269 k := w741303 (h.w482393.pow _) w264588 (by rw [h.lin.l]; omega)
theorem w638747 : (P.W₀ + P.w103826) * P.w188269 k ≤ P.v := by
  w393568 h
  w498814 h
theorem w489281 : 2 ^ (3 * P.T / 4 + w824431.C₂) * P.w188269 k ≤ P.v := by
  have := h.sc.w283887
  exact w741303 ((w938593.w476123 _).mul h.w934218) h.w857491.v.lo (by w194761 h)
theorem w865680 : P.w219224 ≤ P.T := by w194761 h
theorem w196100 : P.w219224 ^ 2 ≤ P.z ^ w824431.e' := w741303 (h.w857491.w219224.up.pow _) (h.w857491.z.lo.pow _) h.sc.τ
theorem w401455 : w824431.C₃ ≤ P.z := by
  w393568 h
  w498814 h
theorem w688768 : (Nat.log 2 P.T + 2) ^ w824431.C₃ ≤ P.lam := w741303 (h.w338392.pow _) h.w857491.lam.lo h.sc.ζ
theorem w461860 : w824431.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  w393568 h
  w498814 h
theorem w372952 : P.W₃ * 2 ^ (2 * P.w219224) * (P.w219224 + 1) ≤ P.v := by
  have := h.sc.w₃
  exact w741303 ((h.w857491.W₃.up.mul (.w476123 _)).mul (h.w857491.w219224.up.add .v122109)) h.w857491.v.lo (by w194761 h)
theorem w071323 : 2 ^ (P.T / 2 + 2 * P.w219224 + P.kt) * P.T ^ w824431.C₃ ≤ P.v := by
  have := h.sc.w283887
  have := h.sc.kt
  exact w741303 ((w938593.w476123 _).mul ((h.w482393.v558824 (by omega)).pow _)) h.w857491.v.lo (by w194761 h)
theorem w283371 : w824431.C₃ * P.v₀ ≤ P.v := by
  w393568 h
  w498814 h
theorem w069990 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  w393568 h
  w498814 h
theorem w930564 : 2 ≤ P.w219224 := by w194761 h

end w357961.v810778.Choice
