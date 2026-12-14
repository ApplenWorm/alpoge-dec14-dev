module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace w920300.v335278

open Complex

theorem w773874 {α : Type} (f : α × ℕ → ℂ) (hf : Summable f) :
    HasProd (fun a => Complex.exp (∑' j, f (a, j))) (Complex.exp (∑' x, f x)) := by
  exact (hf.hasSum.prod_fiberwise fun a => (hf.prod_factor a).hasSum).cexp

end w920300.v335278
