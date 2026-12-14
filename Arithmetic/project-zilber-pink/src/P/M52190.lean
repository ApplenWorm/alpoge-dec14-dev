module
public import P.M24752
public import P.M40988

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w566519.w616240 (g : w566519) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.w158275 i, ∀ μ' ∈ g.w158275 i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.w158275 i) → a m μ = 0

def v088177.w464261 {g : w566519} (S : v088177 g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def w202927 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : v052466) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.v804745 (lam ^ c) Y → ω.v820467 Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.w223076 ω q n (v108763 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def w416668 : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w386538 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.w223076 sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def w354439 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.w514595 sc (q α) (S α).w321324) (R D ε : ℝ), w.w839363 J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (w282358 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ w282358 P) → (∀ P, 0 ≤ w282358 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, w131897 → Fin (v k.1)),
      w369767 (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : v746865.v001272 w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • w851296 w.A.tow058570
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.v377735 (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.w664959 ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / sc.T -
          100 * ε * w282358 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def w327258 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → v088177 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772),
      (Fintype.card w743383 : ℝ) ≤ Real.exp sc.T → (Fintype.card w700772 : ℝ) ≤ Real.exp sc.T →
      w369767 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (w340002 β)] (U : ∀ β, w131897 → ZMod (w340002 β)),
      (∀ β, w369767 (U β)) → (∀ a, w704569 (U (.inl a)) T₀) → (∀ b, w704569 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω β => E β ω) ∧
        ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ sc.τ / 4) →
      (w340002 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : w131897 → ℤ), Loc V₀ → Loc V₀' →
      v780494 (fun ω => V₀ ω ≠ w136914 X ω + u * w136914 (U (.inr j)) ω) ≤ sc.τ / 4 →
      v780494 (fun ω => V₀' ω ≠ w136914 X ω + u' * w136914 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.w937997 sc (fun α => (S α).w321324) (fun α => α.elim V₀ fun β => w136914 (U β)) x →
      w.w937997 sc (fun α => (S α).w321324) (fun α => α.elim V₀' fun β => w136914 (U β)) x' →
      dist ((w.A.pl q₀).v885041 (g.β.toNNReal • x)) ((w.A.pl q₀).v885041 (g.β.toNNReal • x')) ≤ g.β / sc.T

def w796216 : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : w178017) (m : ℕ) (ℓ : ℝ) (sc sc₁ : w816080) (g : w566519) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w111917 c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (w785716 : Fin k → v298554 g L) (iA w563421 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (w568087 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ w568087 ∧ w568087 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (w785716 α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (w563421 α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1) ∧ (∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (w785716 α).w024352 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * w568087 * w155627 (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (w785716 α).w024352 (r α * μ) ≤ (∑ α, r α) * w568087 * w155627 (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (w785716 α).n ≤ 4 * (∑ α, r α) * w568087 + k * ℓ ^ c ∧
      ∀ (w875734 : ℕ) [NeZero w875734] (w430843 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ w875734 → Real.log w875734 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ w430843 (w785716 α).n + 1 ∧ w430843 (w785716 α).n + 1 ≤ w875734 ∧
          Real.exp (ℓ ^ c) ≤ w430843 (w785716 α).n + 1) →
        ∀ (w412579 : ∀ α, w.w514595 sc₁ (w430843 (w785716 α).n + 1) (g.w771401 (iA α) (w563421 α)))
          (JB : ∀ α, w.w514595 sc w875734 ((w785716 α).w114037 (iA α))),
          w.w839363 w412579 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (w430843 (w785716 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.w839363 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def w937835 : Prop :=
  Nonempty w178017 → w416668 → w796216 → w354439 → w327258 →
    ∀ δ : ℝ, δ < 1 / 2 → w870938 δ

end w883580
