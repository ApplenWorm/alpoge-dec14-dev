import P.M93817

noncomputable section

namespace w403962.w364144

open NumberField

def w268216 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : w759676.w897378 L) (q : ℕ)
    (y : L), w759676.v367619 w q → (∀ h, w759676.w073460 w h → h y = y) →
    ∃ n : ℤ, w759676.w397832 w q y = n

def w809290 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w759676.w897378 L) (q : ℕ) (v : ℤ) (y y' : L),
    w759676.v367619 w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |w759676.w397832 w q y| ≤ padicValInt q v

def w269147 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w759676.w897378 L) (q : ℕ),
    w759676.v367619 w q →
    (∀ a : ℚ, a ≠ 0 → w759676.w397832 w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      w759676.w397832 w q (y * y') =
        w759676.w397832 w q y + w759676.w397832 w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ w759676.w397832 w q y) ∧
      (w.valuation L y = 1 ↔ w759676.w397832 w q y = 0)

def w051933 : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def w716013 : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (w433707 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → w433707 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = w439130.v023688 v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * w439130.v023688 v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = w433707 q

def w585467 : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ w439130.v023688 v / A + w439130.v023688 E + δ ^ 2

end w403962.w364144
