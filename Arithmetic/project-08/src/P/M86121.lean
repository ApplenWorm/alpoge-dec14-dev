module

public import P.M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {A B C A' B' G L Y : v287062 a}

theorem w915175 (h : v874542 A B) (s : ℝ≥0) : v874542 (s • A) B := by
  simpa only [v287062.v660773] using h.smul s 1

theorem w017564 (h : v874542 A B) (s : ℝ≥0) : v874542 A (s • B) := by
  simpa only [v287062.v660773] using h.smul 1 s

theorem v942212 {s : ℝ≥0} (hs : s ≠ 0) (A : v287062 a) : s⁻¹ • s • A = A := by
  rw [v287062.v464683, inv_mul_cancel₀ hs, v287062.v660773]

theorem v719605 {s : ℝ≥0} (hs : s ≠ 0) (A : v287062 a) : s • s⁻¹ • A = A := by
  rw [v287062.v464683, mul_inv_cancel₀ hs, v287062.v660773]

theorem w515240 {s : ℝ≥0} (hs : s ≠ 0) (h : v874542 (s • A) B) : v874542 A B := by
  simpa only [v942212 hs] using w915175 h s⁻¹

theorem w496338 (h : w499469 A B C) : v874542 C A := h.v670676 A.w863753 h.1.symm

theorem w110205 (h : w499469 A B C) : v874542 C B := h.v670676 h.1 B.w863753

theorem w133998 (h : w499469 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem w628922 {c : ℝ≥0} (h : Le G (c • L)) : v874542 G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : w087324 G G ≤ 0 := by
      simpa [w286814] using h.w064953 G.w863753 h.v670676.symm
    have h₂ : w225675 (G.f 0) = 0 := by
      rw [w946482] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : w225675 (G.h 0) = 0 := by rw [G.w944535 (w689043 0), h₂]
    refine (L.w863753.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [w196176.1 h₂]; simp
    · rw [w196176.1 h₃]; simp
  · exact (w515240 hc h.v670676.symm).symm

theorem w695699 (h : Le A B) (hA : v874542 A Y) (hB : v874542 B Y) : w219913 B A Y = (w087324 B Y - w087324 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have w060523 : v874542 D Y := hD.w748853 hA hB
  rw [w818368 hD w060523, hD.w087324 hA w060523]
  ring

theorem w163383 (h : v874542 L Y) (s t : ℝ≥0) : w219913 (s • L) (t • L) Y = |(s : ℝ) - t| * w087324 L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [w340639, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [w695699 (w196144 L hst) (w915175 h t) (w915175 h s), w286814, w286814,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem w824114 (s : ℝ≥0) (A B Y : v287062 a) : w219913 (s • A) (s • B) Y = s * w219913 A B Y := by
  simpa only [v287062.v660773, NNReal.coe_one, mul_one] using w520721 s 1 A B Y

theorem w305652 (t : ℝ≥0) (A B Y : v287062 a) : w219913 A B (t • Y) = t * w219913 A B Y := by
  simpa only [v287062.v660773, NNReal.coe_one, one_mul] using w520721 1 t A B Y

theorem w302790 (hAB : v874542 A B) (hBC : v874542 B C) (hAC : v874542 A C) (Y : v287062 a) :
    w219913 A C Y ≤ w219913 A B Y + w219913 B C Y := by
  rw [← w342969 (w467018 hAB) (w467018 hBC.symm) hAC]
  exact w378000 (w467018 hAB) (w467018 hBC.symm).symm hAB hAC B.w863753 hBC Y

theorem v637389 (hA : w499469 A C A') (hB : w499469 B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.v670676
  have hA' : v874542 A A' := (w496338 hA).symm
  have hB' : v874542 B A' := (hA.v670676 hAB hB.1.symm).symm
  have hC' : v874542 C A' := (w110205 hA).symm
  refine w618679 (hB.v670676 hB' hC').symm ?_
  rw [w342969 hB hA hAB.symm, w695699 h hA' hB', hB.w087324 hB' hC', hA.w087324 hA' hC']
  linarith

theorem w926917 (hA : w499469 A C A') (hB : w499469 B C B') (hAB : v874542 A B) (h : Le A' B') : Le A B := by
  have hC : v874542 C A := hA.1.symm
  refine w618679 hAB ?_
  rw [← w342969 hB hA hAB.symm, w695699 h (w496338 hA) (hB.v670676 hAB.symm hC), hB.w087324 hAB.symm hC,
    hA.w087324 A.w863753 hC]
  linarith

theorem w122139 (w748681 : Le A L) (hAB : v874542 A B) (hB : v874542 B L)
    (h : w219913 B A L ≤ (w087324 B L - w087324 A L) / 2) : Le A B := by
  have hA := w748681.v670676
  obtain ⟨D, hD⟩ := w748681
  have hBD : v874542 B D := (hD.w748853 hAB hB.symm).symm
  have hDL : v874542 D L := (w110205 hD).symm
  refine w926917 hD (w467018 hBD) hAB (w618679 ((w467018 hBD).v670676 hB hDL).symm ?_)
  rw [w342969 (w467018 hBD) hD hAB.symm, (w467018 hBD).w087324 hB hDL]
  linarith [hD.w087324 hA hDL]

end w357961.w080701.w564828
