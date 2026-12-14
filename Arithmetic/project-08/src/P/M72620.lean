import P.M00409

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w619912 : w669118 := by
  intro A d n W P hP
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [W.w886819.w144903]
  obtain ⟨-, h, h'⟩ := w387030 w513829 hP
  obtain ⟨𝒥, w117811, -⟩ := W.w647818.w515110
  have eq := (w117811 P h h').2
  have B := W.w453731 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact w345776 (𝒥 P h h') (w682037 W.b W.J) (w684300 W.w647818.w865349) fun x hx =>
      ⟨(W.w647818.mem x hx).1, (W.w647818.mem x hx).2.trans (by exact_mod_cast w894491)⟩
  · refine (B.w305471 E a hE).trans (le_of_eq ?_)
    simp only [w178017.w721885]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end w439130.E.w178017
