module

public import P.M09897
public import P.M47331

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
def w101917 (v : v954643 p) : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => w166090 w383107 v
  | (s : ZMod p) => e p 0 + s • w166090 w383107 v
open Classical in
def w351248 (z : OnePoint (ZMod p) → M.F) : w250134 p M :=
  v090231 p (Finset.univ.map (v343061 p)) fun v => z (Function.invFun (v343061 p) v)
def v287062.w883963 (X : v287062 a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : v954643 p) : M.F :=
  (w351248 fun s => X.F (w101917 v s)).w467236 j (0 : K) (w231339 p X.w224517 j θ ϱ)

end w357961.w080701
