module

public import P.M37059

@[expose] public section

namespace w357961.v810778.Choice
open v795747 w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)

variable {k : w016332} {w824431 : w142268} {P : v037641} {g : w799138} (h : Choice k w824431 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : w938593 x g.ν := h.w857491.μ.v558824 hx

structure v721114 (k : w016332) (w824431 : w142268) (P : v037641) (g : w799138) : Prop where
  a : w938593 k.a g.ν
  e : w938593 k.e g.ν
  K : w938593 k.K g.ν
  n₀ : w938593 k.n₀ g.ν
  cp : w938593 k.cp g.ν
  x : w938593 w824431.x g.ν
  C : w938593 w824431.C g.ν
  C₂ : w938593 w824431.C₂ g.ν
  C₃ : w938593 w824431.C₃ g.ν
  n₄ : w938593 w824431.n₀ g.ν
  β : w938593 w824431.β g.ν
  w241775 : w938593 w824431.K g.ν
  ζ : w938593 g.ζ g.ν
  τ : w938593 g.τ g.ν
  I₁ : w938593 P.I₁ g.ν
  I₂ : w938593 P.I₂ g.ν
  l : w938593 P.l g.ν
  l₂ : w938593 P.l₂ g.ν
  w393528 : w938593 P.w393528 g.ν
  q₁ : w938593 P.q₁ g.ν
  d : w938593 P.d g.ν
  Λ : w938593 P.Λ g.ν

theorem w993781 : v721114 k w824431 P g := by
  have := h.sc.w283887
  constructor <;> exact h.small (by w194761 h)

macro "w516837 " h:ident : tactic => `(tactic| (cases Choice.w857491 $h; cases Choice.w993781 $h))

theorem w923073 : w856118 k.K 0 := h.K
theorem w065356 : w938593 P.T (g.τ + 16) := by
  refine w938593.v558824 (y := 16 * P.w219224) ?_ (by w194761 h)
  w516837 h
  w097356 h
theorem w080620 : w856118 P.T g.τ := by
  exact h.w857491.w219224.lo.v558824 (by w194761 h)
theorem w482393 : w938593 (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.w065356
  w516837 h
  w097356 h
theorem w411972 : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.w065356.w115411
  w194761 h
theorem w338392 : w938593 (Nat.log 2 P.T + 2) g.ν := h.small h.w411972
theorem w406530 : w938593 P.v080436 g.ν := h.w338392.v558824 (Nat.le_succ _)
theorem w442303 : w938593 P.H P.b := h.w857491.H.up.v558824 (Nat.le_succ _)
theorem w507456 : w938593 P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  w516837 h
  rw [h.h]
  w097356 h
theorem w581595 : w938593 (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  w516837 h
  w097356 h
theorem w677823 : w938593 P.w791396 g.α₀ := by
  have := h.w581595
  rw [h.lin.w791396]
  w516837 h
  w097356 h
theorem w413463 : w938593 (w553964 (2 ^ (P.l + 1))) (3 * g.ν) := (w938593.w476123 _).w553964 (h.small (by w194761 h))
theorem w400672 : w938593 (w553964 (2 ^ P.l₂)) (3 * g.ν) := (w938593.w476123 _).w553964 (h.small (by w194761 h))

macro "w762981 " h:ident : tactic => `(tactic|
  (w516837 $h
   have := Choice.w923073 $h; have := Choice.w065356 $h; have := Choice.w080620 $h; have := Choice.w338392 $h
   have := Choice.w406530 $h; have := Choice.w442303 $h; have := Choice.w507456 $h; have := Choice.w581595 $h
   have := Choice.w677823 $h; have := Choice.w413463 $h; have := Choice.w400672 $h))

omit h in
theorem w701601 (n : ℕ) : card (v188849 n) = 2 ^ n := by simp

theorem w843381 : w938593 (card (P.w935681 k)) (g.A₁ + 3 * g.ν) := by
  rw [w683126 le_rfl]
  w762981 h
  w097356 h
theorem w413787 : w938593 (card (P.w208006 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine w938593.v558824 ?_ (w082664 le_rfl)
  w762981 h
  w097356 h
theorem w271442 : w938593 (card (P.w261443 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.w843381
  have := h.w413787
  rw [Fintype.card_sum, Fintype.card_prod (P.w935681 k), w701601]
  w762981 h
  w097356 h
omit h in
theorem w879021 : w856118 (card (P.w261443 k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.w935681 k), w701601, w683126 le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem w525311 : w938593 (card (P.w633492 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (w250880 _ _), w701601, w683126 le_rfl]
  refine w938593.v558824 ?_ (Nat.add_le_add_right (w082664 le_rfl) _)
  w762981 h
  w097356 h
theorem w057866 : w284317 (card P.w464435) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, w701601, Fintype.card_fin, h.w857491.W₀, ← pow_add, add_assoc]
  rfl

end w357961.v810778.Choice
