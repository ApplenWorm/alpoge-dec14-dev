module

public import P.M66966
import P.M54445

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace v287062
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X G L P R T T' W : v287062 a}
include hM
theorem w896316 (hL : L.w775541) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : v874542 T T') (h0 : w087324 T T' = 0)
    (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : w499469 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (v343061 p s) = T.w803705 s ⊞₂ T'.w803705 s :=
  w564828.w896316 hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem w558514 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : v287062 a, w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ w970258 Y Q ∧
      v874542 P Q ∧ v874542 R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  w564828.w558514 hM hR hP h sat hθ hle
end v287062

end w357961.w080701
