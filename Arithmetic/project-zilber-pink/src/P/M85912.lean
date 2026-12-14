import P.M19091
import P.M33366
import P.M77963

set_option autoImplicit false
noncomputable section
namespace w399838.w764516
open w581521 w693945 K Matrix
variable {D : w063846} {R b : ℕ}

theorem v122270 (c : v783488.w122178 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem w329491 (s : w224615 D R) : ‖v337716 D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (v783589.w085240 R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem w978337 (s : w224615 D R) (c : v783488.w122178 D) (h : w436018 ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, w459039, -⟩ := v783488.w309628.left c
  have : w219439 (w975141 s.1) D.n 0 := ⟨s.2.1.1⟩
  have : w219439 (w975141 s.1) c.N 0 := ⟨(v122270 c).trans s.2.1.1⟩
  have : w779472 ℂ (w975141 s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, w979360, G2⟩ := (w276988.w356777 (w641148 (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (o097893 (w975141 s.1) _ 30)
    (w946645 (w975141 s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, w459039, one_mulVec])).1
  rw [w400815] at G2
  exact ⟨G, w979360, fun i j => (v783589.w085240 _ _ (G2 (i, j, ()))).1⟩

theorem w232513 (s : w224615 D R) (c : v783488.w122178 D) (h : w436018 ℂ R c.B) (l : A 50 R ≤ b) : w149165 D b c := by
  have w774495 := s.1
  have n := s.2.1.1
  obtain ⟨G, w979360, G2⟩ := w978337 s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact w387781 c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (w329491 s) w979360 G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495) l)

variable {F : ℕ → ℕ} (g : w265480 F)
include g
theorem w973157 (h : w276988.w226213 F) : w312246 F := fun D R b s l =>
  have := (J.v124077 g R).trans l
  w330117 (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem w753677 : w948872 (w733626 F) := fun _ R _ s l c h => w232513 s c h.1 ((w276988.w283641 g R (i := 0) (k := 9)).trans (w276988.w298627 g l))
end w399838.w764516
