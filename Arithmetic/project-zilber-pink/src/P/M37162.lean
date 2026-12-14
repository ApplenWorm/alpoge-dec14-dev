module
public import P.M33943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w587673
open w357961 w357961.w080701 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p)))

theorem w954901 (y : M.F) (s : OnePoint (ZMod p)) : v812354 p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := w827568 N (z := fun _ => (0 : M.F)) (V := y) s (by simp [w714229.w971349 N s])
  simpa [w714229.w971349 N s] using h

theorem w309532 (y : M.F) : w784561 N (fun _ => y) = w628217.w220534 _ ((N.card : ℝ≥0) • y) := by
  have H := w739140 N (fun _ => y)
  have hfin : (w628217.w220534 (w143928.v254319 (w702044 p) p) ((N.card : ℝ≥0) • y)).w106031 := by
    unfold w628217.w106031
    rw [w628217.w060490]
    exact ENNReal.zero_ne_top
  refine (H.v561332 hfin ?_).symm
  have hn : w225675 (w784561 N fun _ => y) = (N.card : ℝ) * w225675 y := by
    unfold w784561
    rw [w722065 p _ _ (v343061 (K := w702044 p) p (OnePoint.infty))]
    have e := w954901 N y OnePoint.infty
    unfold v812354 at e
    rw [e, w889675]
    simp
  rw [w628217.w915378, Finset.sum_const, Finset.card_map, hn,
    ← w206583 (w628217.w220534 (w143928.v254319 (w702044 p) p) ((N.card : ℝ≥0) • y)), w628217.w528445, w335579, w659468, w206583]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * w225675 y)]

end w883580.Cone.w587673
