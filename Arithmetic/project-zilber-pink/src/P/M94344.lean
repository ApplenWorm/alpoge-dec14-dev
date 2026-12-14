module
public import P.M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w357961.w080701 w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w047402 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : w250134 p M} (hfin : hb.w106031)
    {D o o' w561566 w733495 S : ℝ} (h0 : D - o ≤ w628217.v748064 ((0 : K) : OnePoint K) (t • F) hb + w733495)
    (hw : w530770 (hb.v892529 w) F ≤ o') (w375690 : hb.v201174 + S ≤ D + o) (hS : w561566 ≤ S) :
    w561566 ≤ w733495 + 2 * o + t * o' := by
  have h1 := w846721 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : w530770 (hb.v892529 w) (t • F) = t * w530770 (hb.v892529 w) F := w659468 _ _ _
  have h3 : (t : ℝ) * w530770 (hb.v892529 w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end w883580.Field.w993584
