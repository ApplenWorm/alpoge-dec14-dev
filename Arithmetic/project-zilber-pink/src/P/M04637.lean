module
public import P.M37059

@[expose] public section

namespace w357961.v810778
open v795747

private theorem w130503 (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @w465553 Val.v509967 c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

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
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem w196189 (k : w016332) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ w824431 : w142268, w824431.e' = e' →
    ∃ P g, Choice k w824431 P g := by
  refine ⟨2 * w195118 k.a + 8, by omega, fun w824431 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + w824431.x + w824431.C + w824431.C₂ + w824431.C₃ + w824431.n₀ + w824431.β +
    w824431.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := w130503 ((10400 + 20 * w824431.C₂ + 2 * w824431.C₃) * w195118 k.a * (10000 + w824431.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + w824431.C₃) * ν := ⟨_, rfl⟩
  have w588974 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have w584924 : w824431.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have w355395 : τ = w195118 k.a * ζ := by subst_vars; unfold w195118 w618703; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + w824431.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, w421773⟩ : ∃ μ, μ = 10 * l + S + w824431.C₃ * (2 * τ) := ⟨_, rfl⟩
  have w576147 : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have w402470 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : w938593 μ ν := by
    have e : μ = (10400 + 20 * w824431.C₂ + 2 * w824431.C₃) * w195118 k.a * (10000 + w824431.C₃) * ν + S := by
      rw [w421773, hl, w355395, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold w938593
    rw [add_mul] at hc
    omega
  have w666504 : 100 * μ ≤ 2 ^ (74 * ζ) :=
    w741303 (w938593.mul (w938593.v458496 100) hμ) (w856118.w476123 _) (by show 100 + ν ≤ 74 * ζ; omega)
  have w058584 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    w741303 (w938593.mul (w938593.v458496 100) (w938593.w476123 _)) (w856118.w476123 _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨w821038, hwb⟩ : ∃ w821038, w821038 = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = w821038 + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, w976298⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = w821038 + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have w714837 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp w976298 w666504 w058584 w421773 hl hτ hl₂ hI₂ hα₀ hS
    omega
  have w018739 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ w714837 w666504 w058584 w421773 hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + w824431.x + w824431.C + w824431.C₂ + w824431.C₃ + w824431.n₀ + w824431.β + w824431.K +
      w824431.C₃ * (2 * τ) ≤ μ := by
    clear * - w421773 hS
    omega
  have w501310 : 2 * τ ≤ w824431.e' * ζ := by
    rw [he, w355395]; ring_nf; omega
  let g : w799138 := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, w821038, w₃, s₁, s₂⟩
  refine ⟨w801598 k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    w149913 k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, w976298, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have w754179 : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, w588974, w576147, w402470, w754179, w714837⟩, ⟨w666504, w058584⟩, hcon, w584924, w501310, w018739⟩

end w357961.v810778
