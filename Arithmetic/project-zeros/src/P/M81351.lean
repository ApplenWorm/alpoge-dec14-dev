module
public import P.M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580.Field.w993584

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w222834 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : w250134 p M} (hfin : hb.w106031)
    {D m o₁ o₂ θ w561566 w733495 S : ℝ} (h0 : D + t * m - o₁ ≤ w628217.v748064 ((0 : K) : OnePoint K) (t • F) hb + w733495)
    (hw : w530770 (hb.v892529 w) F ≤ m + θ) (w375690 : hb.v201174 + S ≤ D + o₂) (hS : w561566 ≤ S) :
    w561566 ≤ w733495 + o₁ + o₂ + t * θ := by
  have h1 := w846721 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : w530770 (hb.v892529 w) (t • F) = t * w530770 (hb.v892529 w) F := w659468 _ _ _
  have h3 : (t : ℝ) * w530770 (hb.v892529 w) F ≤ t * (m + θ) := mul_le_mul_of_nonneg_left hw t.2
  nlinarith

end w920300.v705012
