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

theorem w674330 : 1 ≤ P.I₂ := by
  w194761 h
theorem w399631 : P.α k + 3 ≤ 2 ^ P.I₂ := by
  w762981 h; w498814 h
theorem w514551 : 1 ≤ P.w076845 := by
  exact (Choice.w857491 h).w076845.lo.v585129
theorem w532452 : k.K * P.w076845 ≤ P.w636708 := by
  w762981 h; w498814 h
theorem w760360 : k.n₀ * (P.w076845 + P.w636708) ^ 3 ≤ P.w706241 := by
  w762981 h; w498814 h
theorem w852352 : P.w706241 ∣ 2 ^ P.l₂ := by
  rw [(Choice.w857491 h).w706241]; exact Nat.pow_dvd_pow 2 (by w194761 h)
theorem w771264 : k.K * P.w706241 ≤ 2 ^ P.l₂ := by
  w762981 h; w498814 h
theorem w743392 : k.K * (P.w076845 + P.w636708) * P.w706241 ≤ P.D₁ := by
  w762981 h; w498814 h
theorem w314678 : 1 ≤ P.γ₂ := by
  exact (Choice.w857491 h).γ₂.lo.v585129
theorem w891766 : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.w857491 h).γ₂.up
theorem w189132 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.w791396 := by
  rw [(Choice.lin h).w791396]; w762981 h; w498814 h
theorem w756327 : 1 ≤ P.y₂ k := by
  exact (Choice.w365868 h).v585129
theorem w486045 : card (P.w261443 k) ≤ P.y₂ k := by
  w393568 h; w498814 h
theorem w360849 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  w393568 h; w498814 h
theorem w047207 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  w393568 h; w498814 h
theorem w915526 : P.c₂ + P.W₀ * 2 ^ P.T * P.w949636 k * (4 * (k.K * 2 ^ P.l₂ * w553964 (2 ^ P.l₂)) + 3) + P.s ≤ P.w592014 := by
  w393568 h; w498814 h
theorem w165716 : (w866349 k.K P.w076845 P.w636708 P.l₂).w077896 P.w592014 (P.W₀ * 2 ^ P.T * P.w949636 k) P.σ₂ := by
  have hK := (Choice.K h); w393568 h
  have hC : w856118 (P.w076845 * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    w856118.v964276 (w856118.mul (w284317.lo ‹_›) (w856118.w476123 _)) ‹w938593 k.K g.ν› (by omega) (by clear * - h; w194761 h)
  have hC' : w856118 (P.w636708 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    w856118.v964276 (w856118.mul (w284317.lo ‹_›) (w856118.w476123 _)) ‹w938593 k.K g.ν› (by omega) (by clear * - h; w194761 h)
  dsimp only [w049791.w077896, w866349]
  exact ⟨by w498814 h, by w498814 h⟩
theorem w025995 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.w261443 k) * 2 ^ P.T₂)) ≤ P.w943024 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  w393568 h; w498814 h
theorem w710334 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.w756417 * 2 ^ (k.a * P.I₂ + 1) := by
  w393568 h; w498814 h
theorem w774412 : ∀ b, 2 * (P.w730013 b * (2 ^ (k.a * P.I₂ + 1) + card (P.w633492 k)) + P.w482496 k + 1) ≤ 2 ^ P.Λ := by
  w393568 h; intro b; cases b <;> simp only [v037641.w730013, cond] <;> w498814 h
theorem w883414 : P.w949636 k < 2 ^ P.Λ := by
  w393568 h; w498814 h
theorem w300175 : P.q₂ k ≤ 2 ^ P.Λ := by
  w393568 h; w498814 h
theorem w398654 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.w103826 * 2 ^ P.T) := by
  w393568 h; w498814 h
theorem w668428 : (P.W₀ + P.w103826 + 1) * P.T ^ 5 ≤ P.x₂ := by
  w393568 h; w498814 h
theorem w071046 : P.x₂ ≤ 2 ^ P.T := by
  w393568 h; w498814 h
theorem w934026 : P.W₀ * P.w949636 k ≤ 2 ^ P.T := by
  w393568 h; w498814 h
theorem w586567 : P.c + P.w743629 k * 2 ^ P.T ≤ P.c₂ := by
  w393568 h; w498814 h

theorem v560712 : P.D₁ * P.w320406 k + P.w320406 k < 2 ^ P.d := by
  w393568 h; w498814 h
theorem v720774 : 2 ^ P.d ≤ P.D := by
  exact (Choice.w857491 h).D.lo
theorem v922245 : card (P.w633492 k) + (P.w951392 k + 1) * (P.d + 1) + 3 ≤ P.w219224 := by
  w393568 h; have := Choice.w147108 h; w498814 h
theorem w485701 : 2 * P.w072758 ≤ P.W₃ * 2 ^ (2 * P.w219224) := by
  w393568 h; have := Choice.w009041 h
  apply w741303 (by w606267) (by w864160)
  clear * - h; have := (Choice.sc h).w₃; w194761 h
theorem w531433 : P.c + (P.w743629 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.w072758 * P.w219224 + 1) * 2 ^ P.T + P.s ≤ P.w592014 := by
  w393568 h; have := Choice.w789424 h; w498814 h

end w357961.v810778.Choice
