module
public import P.M17813
public import P.M30483
public import P.M29208
public import P.M60849

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w042531 (w : w178017 L) (c₁ k : ℕ) (sc : w816080) (g : w566519) (sc' : w816080) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.w451918 c₁ sc' g

structure w656129 (w : w178017 L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (w255117 : κ → ℕ)
    [∀ α, NeZero (w255117 α)] (w875734 : ℕ) [NeZero w875734] where
  sc : w816080
  sc₁ : w816080
  g : w566519
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  w654594 : w.w451918 c sc g
  w835297 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : v921748 L
  w238391 : p₀.1.P = q₀
  w116731 : (q₀ : ℕ) ∈ w844987 L
  w993878 : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  w785716 : κ → v298554 g Lp
  iA : κ → ℕ
  w563421 : κ → ℕ
  w755441 : g.K ≤ 2 * Lp
  w614845 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K
  w148122 : ∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1
  w467817 : ∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0
  w111066 : ∀ α, (w785716 α).n ≤ sc.n
  Qs : Finset Nat.Primes
  w552826 : ∀ Q ∈ Qs, w767388 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (w563421 α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  w387922 : ∀ α, w255117 α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  w228705 : ∀ α, w875734 = w255117 α * v' α
  w990192 : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((w785716 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  w534654 : sc.T ^ c ≤ (v₁ : ℝ)
  w890196 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  w664846 : (Fintype.card w.D : ℝ) * Real.log w875734 ≤ z
  w687568 : z ≤ sc.T
  w412579 : ∀ α, w.w514595 sc₁ 1 (w255117 α) (g.w771401 (iA α) (w563421 α))
  JB : ∀ α, w.w514595 sc σ w875734 ((w785716 α).w114037 (iA α))
  R : ℝ
  w231127 : ℝ
  w183586 : ℝ
  ε : ℝ
  w751102 : w.w839363 w412579 R w231127 ε
  w926647 : w.w839363 JB R w183586 ε
  w374580 : 1 ≤ R
  w386130 : R ^ c ≤ g.β
  w734692 : w231127 ≤ sc.G
  w533884 : w183586 ≤ sc.G
  w130531 : 0 ≤ ε
  w421817 : ε ≤ 1
  Ps : Finset (v921748 L)
  w890233 : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.w809109 < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (w563421 α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → v921748 L → ℝ
  w282358 : v921748 L → ℝ
  w196681 : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  w042251 : ∀ α p, s α p ≤ w282358 p
  w509979 : ∀ p, 0 ≤ w282358 p
  a₂ : ℝ
  w232772 : g.β / sc.T ≤ a₂
  w628292 : a₂ ≤ g.β * sc.T
  w066515 : ∀ α, g.β * Real.exp (w563421 α * g.η) ≤ a₂
  sc' : w816080
  w080718 : w816080
  w454187 : w816080
  w976441 : w816080
  inner' : w042531 w c₁ 20 sc g sc'
  w717015 : w042531 w c₁ k sc g w454187
  n₁' : w080718.n = 1
  ω₁' : w080718.ω = sc'.ω
  T₁' : w080718.T = sc'.T
  e₁' : w080718.e = sc'.e
  τ₁' : w080718.τ = sc'.τ
  w315772 : w080718.G = sc'.G
  w200092 : w080718.lo = sc'.lo
  Y₁' : w080718.Y = sc'.Y
  w278255 : w976441.n = 1
  w117372 : w976441.ω = w454187.ω
  w486616 : w976441.T = w454187.T
  w934592 : w976441.e = w454187.e
  w726398 : w976441.τ = w454187.τ
  w818268 : w976441.G = w454187.G
  w082122 : w976441.lo = w454187.lo
  w011399 : w976441.Y = w454187.Y
  N : ℕ
  w161285 : 0 < N
  w265841 : sc'.T ^ c₁ ≤ N
  w880545 : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end w883580.Field.v690086
