module
public import P.M98009
public import P.M24241
public import P.M45975
public import P.M06328
public import P.M74700

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w184830 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, w485894 p (d v)) (hc : ∀ v, w485894 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, w485894 p γ → v010796 B γ (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => (w714229.v957874 B (d v) v ⊞₂ w714229.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * w322081 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        w225675 (v812354 p N y s) ^ 2 :=
  w551565.w492958 B N d c hd hc hy s

end w883580.Cone
