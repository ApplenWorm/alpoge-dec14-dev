import P.M36416

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w790156.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

private theorem w758436 {J : ℝ} (w513829 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ w403962.w515762 J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem w619912 : w669118 := by
  intro A d n W P hP
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [W.w886819.w310904]
  obtain ⟨h, h'⟩ := w758436 w513829 hP
  obtain ⟨𝒥, w117811, -⟩ := W.w647818.w515110
  have eq := (w117811 P h h').2
  have B := W.w453731 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact w345776 (𝒥 P h h') (w682037 W.b W.t) (w684300 W.w647818.w865349) fun x hx =>
      ⟨(W.w647818.mem x hx).1, (W.w647818.mem x hx).2.trans (by exact_mod_cast w894491)⟩
  · refine (B.w305471 E a hE).trans (le_of_eq ?_)
    simp only [w178017.w721885]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end w439130.E.w790156.w178017
