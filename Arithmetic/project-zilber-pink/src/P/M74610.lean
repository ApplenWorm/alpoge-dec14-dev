module
public import P.M30483
public import P.M44901
public import P.M19182
public import P.M53389
public import P.M91876

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w178017
variable (w : w178017 L)

def w062698 {ν : Type} [Fintype ν] (ω : v052466) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → w131897 → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.w953472 ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V →
    dist (w.v040221 P x) (w.v886128.v896483 P n a E) ≤ e

end w178017

structure w646399 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  w321324 : ∀ i, w849085 sc.n (a i)
  w877958 : ∀ i, g.w616240 (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  w056814 : ℝ
  w163821 : g.β ≤ w056814
  w288613 : w056814 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  w938749 : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ w056814 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    w056814 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : w131897 → w778835 w.D N
  T₀ : w131897 → w743383
  T₁ : w131897 → w700772
  w630560 : (Fintype.card w743383 : ℝ) ≤ Real.exp sc.T
  w590745 : (Fintype.card w700772 : ℝ) ≤ Real.exp sc.T
  w405995 : w369767 fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, w131897 → w778835 w.D (w340002 γ)
  w154405 : ∀ γ, w369767 (U γ)
  w459856 : ∀ a, w704569 (U (.inl a)) T₀
  w380393 : ∀ b, w704569 (U (.inr b)) T₁
  w725041 : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 γ ∧ (Fintype.card w.D : ℝ) * Real.log (w340002 γ) ≤ sc.T
  w290250 : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
    w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (U γ))
  w868008 : (w340002 (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace w646399
variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]
  (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

def V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L := fun α => α.elim (w.w623945 1 w696289.X) fun γ => w.w623945 1 (w696289.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => w696289.w056814.toNNReal * w696289.a i m μ

def w875043 (lo hi : ℝ) : Prop :=
  ∀ m μ, (w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end w646399

def w555471 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)
      (p : v921748 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      w696289.w875043 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (w696289.τ • u) = 0 → p.1.ι (w696289.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : w131897 → 𝓞 L), Loc V₀ → Loc V₀' →
      v780494 (fun o => V₀ o ≠ w.w623945 1 w696289.X o + u * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ sc.τ / 4 →
      v780494 (fun o => V₀' o ≠ w.w623945 1 w696289.X o + u' * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.w937997 sc w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (w696289.U γ)) x →
      w.w937997 sc w696289.a (fun α => α.elim V₀' fun γ => w.w623945 1 (w696289.U γ)) x' →
      dist ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x)) ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x')) ≤ g.β / sc.T

end w883580.Field.v690086
