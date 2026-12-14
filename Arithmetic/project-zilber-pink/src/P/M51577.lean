module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w001460 (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def v918804 (S : ℝ) : ℝ := S⁻¹ ^ 20

def w913560 (ω : v052466) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w098394 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → w131897 → ZMod m) (V : σ → w131897 → ℤ) : Prop :=
  w369767 (fun o α => E α o) ∧ ∀ α, v780494 (fun o => E α o ≠ w398963 m (V α) o) ≤ τ

def w733139 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, w849085 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V

def w323743 (ω : v052466) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace w178017
variable (w : w178017)

def v896483 (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  w381257 Finset.univ fun α => w.v439092 P n (a α) (E α)

def w006080 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V →
        dist (w.A.w420401 P y) (w.v896483 P n (a P) E) ≤ f P

def w463243 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) (B e : ℝ) : Prop :=
  w.w006080 ω S n a V (S ^ 3) B e

def v753664 (ω : v052466) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → w131897 → ZMod (q α), w369767 (fun o α => X α o) → w.w463243 ω S n a (fun α => w136914 (X α)) B e

end w178017
end Family

end w883580
