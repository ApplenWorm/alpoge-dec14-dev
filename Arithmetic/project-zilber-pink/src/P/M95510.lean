module
public import P.M30483
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w913560 (ω : v052466) (S G : ℝ) : Prop := w883580.w913560 ω S G ∧ w.w231743 ω ∧ w.w809109 ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w323743 (ω : v052466) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def w098394 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (V : σ → w131897 → 𝓞 L) : Prop :=
  w369767 (fun o α => E α o) ∧ ∀ α, v780494 (fun o => E α o ≠ w.w293067 P n (V α o)) ≤ τ

def w733139 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, w849085 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V

def w006080 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V →
        dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E) ≤ f P

def w463243 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.w006080 ω S n a V (S ^ 3) B e

def v753664 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → w131897 → w778835 w.D (q α), w369767 (fun o α => X α o) →
    w.w463243 ω S n a (fun α o => w136914 (w.v072991 β) (X α o)) B e

end Family

end w178017

end w883580.Field.v690086
