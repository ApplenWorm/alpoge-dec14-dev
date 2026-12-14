module

public import P.M15467
public import P.M93305

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
theorem w875087 [IsAlgClosed K] (hM : M.v296260 = 1) (X : v287062 a) :
    Nonempty (w882689 X) := by
  obtain ⟨O', d, X', w133764, ⟨B⟩⟩ := w037334 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := w342987.w635851 ⟨⟨_, O', d⟩, X, X', w133764, B⟩
  exact (P.w748276 T.src.one).elim (w882689.v478784 hM E.i X)
end w357961.w080701
