module
public import P.M00513
public import P.M48366
public import P.M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def v922859 (sc : w816080) (τ' : ℝ) (y : w889322 w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → sc.ω.w953472 e fun P =>
    ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      (∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.w420401 P (y.Y X)) ((w.core P).v133105 (yp P E)) ≤ e

def w501028 (g : w566519) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.w158275 i).indicator 1 μ else 0

def w200977 (g : w566519) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.w158275 i).indicator 1 μ
    else 0

def w176730 (g : w566519) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.w158275 i).indicator 1 μ

end w920300.v359527
