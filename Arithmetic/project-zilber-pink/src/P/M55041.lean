import Mathlib
import P.M79764
import P.M51324

set_option autoImplicit false
noncomputable section
namespace w399838.w651187

theorem w755450 {R R' : ℕ} {x : ℂ} (h : w123946 R x) (l : R ≤ R') : w123946 R' x := by
  obtain ⟨P, p0, p1, p2, w042049⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), w042049⟩

theorem w882576 (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem w084074 : w821544 := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact w755450 (w581521.w643685.P.v599770 (w581521.w643685.P.v957260 hH hz l) le_rfl) (w882576 R)

end w399838.w651187
