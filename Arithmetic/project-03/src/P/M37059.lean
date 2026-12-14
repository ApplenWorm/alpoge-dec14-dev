module

public import P.M33067
public import P.M17606

@[expose] public section

namespace w357961.v810778
open v795747

structure w799138 where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ w821038 w₃ s₁ s₂ : ℕ)

structure w900565 (k : w016332) (w824431 : w142268) (P : v037641) (g : w799138) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + w824431.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.w821038 + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.w821038 + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  w393528 : P.w393528 = g.ζ
  w791396 : P.w791396 = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  w128421 : P.w128421 = P.kt

structure w644832 (k : w016332) (w824431 : w142268) (P : v037641) (g : w799138) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.w219224
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.w219224
  w283887 : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + w824431.x + w824431.C + w824431.C₂ + w824431.C₃ + w824431.n₀ + w824431.β + w824431.K +
    w824431.C₃ * (2 * g.τ) ≤ g.μ
  ζ : w824431.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ w824431.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.w219224 = g.Ω + 4 * g.ζ

structure w353565 (P : v037641) (g : w799138) : Prop where
  μ : w938593 g.μ g.ν
  z : w284317 P.z g.ζ
  lam : w284317 P.lam g.ζ
  w219224 : w284317 P.w219224 g.τ
  H : w284317 (P.H + 1) P.b
  π : w284317 P.π g.p
  q : w284317 P.q (22 * g.ζ)
  w392597 : w284317 P.w392597 g.R
  w816339 : w284317 P.w816339 g.R
  w342685 : w284317 P.w342685 g.R
  w972207 : w284317 P.w972207 (g.p + 1032 * g.τ)
  y : w284317 P.y (g.Γ + g.Ω)
  γ₁ : w284317 P.γ₁ g.Γ
  k₀ : w284317 P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : w284317 P.σ₁ g.s₁
  Co : w284317 P.Co (2 * g.A₁ + 2 * g.ζ)
  w767558 : w284317 P.w767558 (4 * g.A₁ + 3 * g.ζ)
  no : w284317 P.no (12 * g.A₁ + 10 * g.ζ)
  w741821 : w284317 P.w741821 (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : w284317 P.γ₂ P.I₂
  W₀ : w284317 P.W₀ g.w₀
  w103826 : w284317 P.w103826 g.w821038
  W₃ : w284317 P.W₃ g.w₃
  σ₂ : w284317 P.σ₂ g.s₂
  σ₃ : w284317 P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  w076845 : w284317 P.w076845 (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  w636708 : w284317 P.w636708 (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  w706241 : w284317 P.w706241 (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  w592014 : w284317 P.w592014 (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  w943024 : w284317 P.w943024 (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  w756417 : w284317 P.w756417 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : w284317 P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : w284317 P.D₁ (25 * (g.A₂ + P.I₂))
  D : w284317 P.D P.d
  v₀ : w284317 P.v₀ g.Ω
  v : w284317 P.v (g.Ω + 5 * g.ζ)
  C₀ : w284317 P.C₀ (23 * g.ζ)
  C₀' : w284317 P.C₀' (24 * g.ζ)
  n : w284317 P.n (73 * g.ζ)
  kt : w284317 P.kt (74 * g.ζ)
  Δ : w284317 P.Δ (g.Ω + P.T)
  m₃ : w284317 P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : w284317 P.g (g.Ω + P.T + 11 * g.ζ)
  s : w284317 P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : w284317 P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : w284317 P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : w284317 P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : w284317 P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : w284317 P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  w763186 : w284317 P.w763186 (g.Ω + 167 * g.ζ)

structure Choice (k : w016332) (w824431 : w142268) (P : v037641) (g : w799138) : Prop where
  lin : w900565 k w824431 P g
  sc : w644832 k w824431 P g
  w857491 : w353565 P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : v037641) (g : w799138) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.w821038 + g.A₂ + P.I₂
  p : g.p = g.w821038 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.w821038 + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.w821038 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.w821038 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.w821038 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.w821038 + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.w821038 + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  w393528 : P.w393528 = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  w128421 : P.w128421 = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.w219224 ∧
    g.w821038 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.w219224

theorem Choice.flat {k : w016332} {w824431 : w142268} {P : v037641} {g : w799138} (h : Choice k w824431 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.w821038 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.w821038 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨w802905, w538570, w179563, w413218, w225275, w939991⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.w393528, l.q₁, ?_, l.w128421, w802905, w538570, I₁ ▸ w179563, I₂, w413218,
    ?_, l.l ▸ Nat.le_add_right .., w225275, by omega, Ω ▸ w939991⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [v037641.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, v037641.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "w194761 " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.w393528, fl.q₁, fl.d, fl.w128421] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "w498814 " h:ident : tactic => `(tactic|
  ((with_reducible first | apply w741303 | apply w840543); (· w606267); (· w864160); (· clear * - $h; w194761 $h)))
macro "w097356 " h:ident : tactic => `(tactic| (apply w938593.mono; (· w606267); (· clear * - $h; w194761 $h)))
macro "w475664 " h:ident : tactic => `(tactic| (apply w856118.mono; (· w864160); (· clear * - $h; w194761 $h)))

end w357961.v810778
