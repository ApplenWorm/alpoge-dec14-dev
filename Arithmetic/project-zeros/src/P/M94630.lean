module
public import P.M93831

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

def _root_.w883580.w178017.w124504 (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q w856897 : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1)) : w.A.M.F :=
  w381257 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • w851296 w.A.tow058570
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end w920300
