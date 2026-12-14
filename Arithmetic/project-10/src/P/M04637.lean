module

public import P.M37059

@[expose] public section

namespace w357961.v810778
open v795747

private theorem w130503 (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @w465553 Val.v509967 c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def w618703 (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def w195118 (a : ℕ) : ℕ := a * w618703 a + 1021 * (a * w618703 a + w618703 a) + 1

private def w801598 (k : w016332) (g : w799138) (I₁ I₂ l l₂ T₂ T' : ℕ) : v037641 :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    w392597 := 2 ^ g.R, w816339 := 2 ^ g.R, w342685 := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), w767558 := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, w393528 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    w076845 := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), w636708 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    w706241 := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    w791396 := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, w975546 := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    w741821 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), w592014 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    w943024 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), w756417 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    w103826 := 2 ^ g.w821038, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), w219224 := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), w972207 := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    w128421 := 2 ^ (74 * g.ζ), w := 3 * T, w763186 := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem w149913 (k : w016332) {g : w799138} (hμ : w938593 g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    w353565 (w801598 k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem w196189 (k : w016332) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ w824431 : w142268, w824431.e' = e' →
    ∃ P g, Choice k w824431 P g := by
  refine ⟨2 * w195118 k.a + 8, Nat.le_add_left .., fun w824431 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + w824431.x + w824431.C + w824431.C₂ + w824431.C₃ + w824431.n₀ + w824431.β + w824431.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, w095620, hν⟩ := w130503 ((10400 + 20 * w824431.C₂ + 2 * w824431.C₃) * w195118 k.a * (10000 + w824431.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + w824431.C₃) * ν := ⟨_, rfl⟩
  have w065344 : 10000 * ν + w824431.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + w824431.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + w824431.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have w353366 : τ = w195118 k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, w195118, w618703]; ring
  have μν : w938593 μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * w824431.C₂ + 2 * w824431.C₃) * w195118 k.a * (10000 + w824431.C₃) * ν + S := by rw [hμ, hl, w353366, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := w741303 ((w938593.v458496 _ : w938593 100 100).mul μν) (.w476123 _) (by omega)
  have w219224 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := w741303 ((w938593.v458496 _ : w938593 100 100).mul (.w476123 _)) (.w476123 _) (by omega)
  obtain ⟨w821038, hwb⟩ : ∃ w821038, w821038 + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := w821038 + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : w799138 :=
    { ν, ζ, μ, τ, A₁, A₂, p, w821038, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := w821038 + A₂ + I₂
      R := w821038 + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := w821038 + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨w801598 k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, w149913 k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨w095620, (Nat.le_add_right ..).trans w065344.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, w219224⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans w065344.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ w824431.e' * ζ
    rw [he, w353366, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end w357961.v810778
