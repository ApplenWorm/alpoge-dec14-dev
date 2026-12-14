import P.M77963
import P.M94718
import P.M06671

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.w276988.w236054
open w581521 K w399875.w497977
theorem v490912 (cn : w964983.w731612) {F : ℕ → ℕ} (g : w265480 F) (co : w731612 F) (sz : w226213 F) : w795207 (w733626 F) := fun D R b s l => by
  obtain ⟨c, -⟩ := w139441.at co g s 0 1
  obtain ⟨z, -⟩ := w139441.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := w099830 g s 1
  replace l := (w283641 g R (i := 1) (j := 9) (k := 2)).trans (w298627 g l)
  generalize F^[1] R = r at c z s1 l
  have : w219439 (w975141 s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := w450164.w477620 (f := fun (γ : D.w499190 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.w499190 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (o097893 (w975141 s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (o097893 (w975141 s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (w893910 γ m)
  rw [← mul_assoc, ← mul_pow]
  refine w450164.w997105 p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖v089970 γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (w938819 γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (w893910 γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end w399838.w276988.w236054
