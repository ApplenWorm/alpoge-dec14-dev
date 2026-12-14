module

public import P.M71162

@[expose] public section

namespace w357961.v810778.Choice
open v795747 w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)

variable {k : w016332} {w824431 : w142268} {P : v037641} {g : w799138} (h : Choice k w824431 P g)
include h

section
variable (ε ψ cn)

theorem w409358 : w938593 (card (P.w170518 k ε ψ cn).w376745) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.w857491.H.up.mul h.w857491.π.up
theorem w395315 : w938593 (card (P.w170518 k ε ψ cn).w836223) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change w938593 (P.w392597 + (P.w816339 + P.w342685)) _
  w516837 h
  w097356 h
omit h in
theorem w582188 : card (P.w170518 k ε ψ cn).w609625 = P.H * (P.π * 2 ^ P.l) := by simp
theorem w649553 : w938593 (card (P.w170518 k ε ψ cn).w609625) (g.Ω + 10 * g.ζ) := by
  rw [w582188]
  w762981 h
  w097356 h
theorem w907118 : w856118 (card (P.w170518 k ε ψ cn).w609625) (g.Ω + 9 * g.ζ + g.ν) := by
  have : w856118 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.w857491.H, ← pow_succ, Nat.sub_add_cancel (by w194761 h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold w856118
    omega
  rw [w582188]
  w516837 h
  w475664 h
theorem w572666 : w938593 (card (P.w170518 k ε ψ cn).v921748) (g.Ω + 11 * g.ζ) := by
  have e : card (P.w170518 k ε ψ cn).v921748 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) := by simp
  rw [e]
  w516837 h
  w097356 h
theorem w119719 : w938593 (card (P.w170518 k ε ψ cn).w189078) (g.p + 2 * g.τ) := by
  have e : card (P.w170518 k ε ψ cn).w189078 = card P.w464435 * card (P.w208006 k) +
      (card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.w464435, Fintype.card_prod (P.w170518 k ε ψ cn).w779882,
      Fintype.card_prod (Fin P.w816339), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  w393568 h
  w097356 h
end

omit h in
theorem w904376 : P.w951392 k < P.r k w824431 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem w776485 {j : ℕ} (hj : P.w951392 k ≤ j) : (P.w196953 k).H j = P.h := by
  have : P.i₁ k ≤ P.w951392 k := Nat.le_add_right ..
  simp only [v037641.w196953]
  split_ifs <;> omega

theorem w920856 (j : ℕ) : (P.w196953 k).H j < 2 ^ P.w := by
  simp only [v037641.w196953]
  w762981 h
  split_ifs <;> w498814 h

omit h in
theorem w651243 (d : ℕ) (v : Fin (d + 1) → F) : |(w045634 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.w733006 v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.w513146 v
  rw [w045634, abs_le]
  push_cast
  omega

theorem w185580 {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.w117315 k w824431 φ).v364617 P.D 0 (P.r k w824431) :=
  (Val.w258163 hφ (Nat.zero_le _) le_rfl).v078602
    (Val.w258163 (fun v => h.w857491.D ▸ w651243 P.d v) le_rfl ((Nat.zero_add _).trans_le w904376))

theorem w770741 (φ) : card (P.w117315 k w824431 φ).w229600 * 2 ^ (P.w117315 k w824431 φ).a ≤ 2 ^ P.w128421 := by
  have w250658 : card (P.w117315 k w824431 φ).w229600 = P.r k w824431 := by
    change card (Fin ((P.H + 1) * (P.p k w824431).f670928) ⊕ Fin (P.w951392 k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, v037641.r]
  refine w741303 ((w250658 ▸ h.w926562).mul (.w476123 _)) (.w476123 _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.w128421]
  w516837 h
  w498814 h

theorem w301921 : w938593 (P.h / P.D) (g.Ω + P.T) := (h.w507456.v964276 h.w857491.D.lo).mono (by w194761 h)
theorem w338384 : w938593 P.w128421 (74 * g.ζ) := h.lin.w128421 ▸ h.w857491.kt.up
theorem w649352 : w938593 (2 ^ P.w128421) g.Ω := (w938593.w476123 _).mono (by have := h.sc.kt; w194761 h)
theorem w039533 : w938593 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  w762981 h
  w097356 h

section
variable (ε ψ cn)

local macro "w122928" : tactic => `(tactic|
  (w393568 h
   have := h.w409358 ε ψ cn; have := h.w395315 ε ψ cn; have := h.w649553 ε ψ cn; have := h.w572666 ε ψ cn
   have := h.w119719 ε ψ cn; have := h.w301921; have := h.w338384; have := h.w649352; have := h.w039533
   have := h.w893827; have := h.w476586; have := h.w893011; have := h.w918693; have := h.w272795; have := h.w926562))

theorem w454783 : (P.k₀ + (P.H + 1) * (card (P.w170518 k ε ψ cn).w189078 + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.w170518 k ε ψ cn).w376745 + 1)) * P.T ^ 5 ≤ P.w972207 := by
  w122928
  w498814 h
theorem w051203 : (P.p k w824431).S ≤ card (P.w170518 k ε ψ cn).w609625 := w741303 h.w685903 (h.w907118 ε ψ cn) (by omega)
theorem w554528 : 20 * P.w972207 * P.T ^ 4 + (P.H + 1) * ((P.p k w824431).s + card (P.w170518 k ε ψ cn).w609625) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.w170518 k ε ψ cn).w376745 +
      (P.l + 2) * card (P.w170518 k ε ψ cn).w836223) ≤ P.w763186 := by
  w122928
  w498814 h
theorem w460723 : (10 ^ 5 * (P.w763186 + 2 ^ P.w128421) * (P.w128421 + 1) ^ 3 + 1) * 2 ^ (P.w128421 + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.w338384; have := h.w649352
  w516837 h
  apply w840543
  · w606267
  · w864160
  · clear * - h kt
    w194761 h
theorem w866789 : 10 ^ 7 * (10 ^ 5 * (P.w763186 + 2 ^ P.w128421) * (P.w128421 + 1) ^ 4 +
    P.r k w824431 * (P.T + P.r k w824431 + 1) * (P.w + P.r k w824431 + 1) + P.h₀ + card (P.w170518 k ε ψ cn).v921748 + P.T) ≤ P.y := by
  w122928
  w498814 h
theorem w881348 : 3 * P.w972207 * P.T ^ 2 + (P.H + 1) * (P.p k w824431).α + P.T ≤ 2 ^ (P.l + 1) * P.w342685 := by
  have := h.w272795
  w762981 h
  w498814 h
theorem w870161 : P.h / P.D + 1 ≤ P.c₁ := w741303 (h.w301921.add .v122109) h.w857491.c₁.lo (by w194761 h)
theorem w778536 : (P.k₀ + card (P.w170518 k ε ψ cn).w836223 * 2 ^ (P.l + 1) + card (P.w170518 k ε ψ cn).w376745 * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  w122928
  w498814 h
theorem w278508 : card P.w464435 * (card (P.w935681 k) * 2 ^ (P.l + 1) + P.w229864 k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  w393568 h
  w498814 h
theorem w259019 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  w762981 h
  w498814 h
theorem w500304 : ((P.pre k).S + (P.pre k).cm + (P.p k w824431).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.w893827; have := h.w476586; have := h.w893011; have := h.w301921
  w516837 h
  w498814 h
theorem w198214 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : w856118 P.h (g.Ω + 22 * g.ζ + P.T) := (h.w857491.h₀.lo.mul (.w476123 _)).v558824 (h.h ▸ Nat.le_succ _)
  w762981 h
  w498814 h
theorem w074476 : 64 * P.r k w824431 * 2 ^ (card (P.w170518 k ε ψ cn).w376745 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine w741303 (((w938593.v458496 _ : w938593 64 64).mul h.w926562).mul (.w476123 _)) (.w476123 _) ?_
  w122928
  w498814 h
theorem w962965 : 4 * P.r k w824431 * (2 * (P.D * P.h) + 1) ^ P.r k w824431 *
    2 ^ ((P.k₀ + card (P.w170518 k ε ψ cn).w836223 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k w824431 + card (P.w170518 k ε ψ cn).w376745 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  w122928
  have range : w938593 (2 * (P.D * P.h) + 1) P.w := by w097356 h
  have count : w938593 (P.h + P.r k w824431 + card (P.w170518 k ε ψ cn).w376745 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by w097356 h
  refine w840543 (((((w938593.v458496 _ : w938593 4 4).mul h.w926562).mul (range.pow _)).mul (.w476123 _)).mul count) (.w476123 _) ?_
  w498814 h
end

theorem w494989 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : w655722 (P.w170518 k ε ψ cn) (P.w117315 k w824431 φ) (P.w196953 k) (P.p k w824431) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k w824431) P.h P.h₀ P.w972207 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.w229864 k)
    P.g P.m₁ P.m₃ P.w128421 P.w P.w763186 where
  hr := rfl
  hh := h.h
  H0 := by simp [v037641.w196953]
  H1 := w776485 le_rfl
  H2 := w776485 (Nat.le_sub_one_of_lt w904376)
  Hw := h.w920856
  ok := h.w185580 hφ
  w747348 := h.w770741 φ
  w583709 := w840543 (w938593.v224196.mul h.w857491.D.up) (.w476123 _) (by have := h.sc.kt; w194761 h)
  cells := h.w568345
  w744651 := h.w744651
  w067630 := h.w180261
  x1 := h.w454783 ε ψ cn
  w838305 := h.w623347
  faces := h.w051203 ε ψ cn
  size := h.w554528 ε ψ cn
  w247127 := h.w460723
  w917848 := h.w866789 ε ψ cn
  w312839 := h.w881348
  c1 := h.w870161
  g1 := h.w778536 ε ψ cn
  w021248 := h.w278508
  w542764 := h.w259019
  w737610 := h.w500304
  w676341 := h.w198214
  acc := h.w074476 ε ψ cn
  w464261 := h.w962965 ε ψ cn

end w357961.v810778.Choice
