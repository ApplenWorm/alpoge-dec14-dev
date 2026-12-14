module
public import P.M69870
public import P.M44762

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466

def w702647 (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def w798301 {p n : ℕ} {I : Type} (E : I → w131897 → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : w131897 → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def w617411 (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.v296260 p n (b j) +
    ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p fun μ => b i m μ - b j m μ) (w883580.v036057 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.v296260 p n (b α)

end w883580.Field
