module
public import P.M75473
public import P.M97304
public import P.M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem w993558 : w318935 w592841 (0, 1) := by
  unfold w318935 w592841
  decide

theorem w036501 {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S') :
    v974137 (w655082 h q' R₀ Y) S' 2 (2 / (w841399 h * w288658 β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (w021946 β r : ℝ) + 2 * r := by positivity
  have ht : 0 < w841399 h * w288658 β r := by
    unfold w841399 w288658
    push_cast
    positivity
  have w068746 : ∀ v : Fin 3, v974137 (w803705 (some (w592841 v)) q' Y) S' 2 0 := by
    intro v
    have h1 := v173046.w201624 (q' := fun _ : w386538 Φ β r => q') (some (w592841 v)) (2 * r : ℝ≥0)
      (w889322.smul (w288658 β r : ℝ≥0) Y) hS
    have h2 := v477383.w171939 ((w288658 β r : ℝ≥0)⁻¹) h1
    unfold w803705
    convert h2 using 1
    · unfold w288658
      push_cast
      field_simp
    · simp
  have hc := v477383.w361056 w073045 w993558 (by norm_num)
    (t := Real.toNNReal (w841399 h * w288658 β r)) (by simpa using ht) R₀ w068746
  unfold w655082
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end w920300.v468098
