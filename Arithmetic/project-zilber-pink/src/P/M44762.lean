module
public import P.M04735
public import P.M23163

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466

def w398937 (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

def v896483 {σ : Type} [Fintype σ] (S : w911996 D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : w131897 → σ → ZMod (p ^ n)) : W.M.F :=
  w381257 Finset.univ fun α => w255659 S n (a α) fun ω => E ω α

def v376252 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (b i))

def v296260 (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, w254600 p (w883580.v036057 p (a i))

def w521941 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, w629832 p (w883580.v036057 p (a i)) (w883580.v036057 p (b i))

def w372404 (S : w911996 D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  w501155 (w255659 S n a) (w255659 S n c) E₁ E₂ v

end w883580.Cone
