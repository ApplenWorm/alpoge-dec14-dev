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
  simpa only [w564828.v942212 hs] using w915175 h s⁻¹

theorem w496338 (h : w499469 A B C) : v874542 C A := (Le.v670676 ⟨B, h⟩).symm

theorem w110205 (h : w499469 A B C) : v874542 C B := (Le.v670676 ⟨A, h.symm⟩).symm

theorem w133998 (h : w499469 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem w628922 {c : ℝ≥0} (h : Le G (c • L)) : v874542 G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have w536993 : v874542 D G := hD.1.symm
    have hsum := hD.w087324 G.w863753 w536993
    rw [w286814, NNReal.coe_zero, zero_mul, w946482] at hsum
    have hf : w225675 (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (w225675 (G.f 0)), w536993.w190131])
    have hh : w225675 (G.h 0) = 0 := (G.w944535 (w689043 0)).trans hf
    exact (w915175 L.w863753 0).congr
      ⟨by simp [w903466.w196176.1 hf], by simp [w903466.w196176.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [w564828.v942212 hc] using w017564 h.v670676 c⁻¹

theorem w695699 (h : Le A B) (hA : v874542 A Y) (hB : v874542 B Y) :
    w219913 B A Y = (w087324 B Y - w087324 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have w060523 := hD.w748853 hA hB
  rw [w818368 hD w060523, hD.w087324 hA w060523]
  ring

theorem w163383 (h : v874542 L Y) (s t : ℝ≥0) :
    w219913 (s • L) (t • L) Y = |(s : ℝ) - t| * w087324 L Y / 2 := by
  wlog w082701 : t ≤ s generalizing s t
  · rw [w340639, this t s (le_of_not_ge w082701), abs_sub_comm]
  have hsum := w066093 L t (s - t)
  rw [add_tsub_cancel_of_le w082701] at hsum
  rw [w818368 hsum (w915175 h _), w286814, NNReal.coe_sub w082701,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 w082701))]

theorem w824114 (s : ℝ≥0) (A B Y : v287062 a) : w219913 (s • A) (s • B) Y = s * w219913 A B Y := by
  simpa [v287062.v660773] using w520721 s 1 A B Y

theorem w305652 (t : ℝ≥0) (A B Y : v287062 a) : w219913 A B (t • Y) = t * w219913 A B Y := by
  simpa [v287062.v660773] using w520721 1 t A B Y

theorem w302790 (hAB : v874542 A B) (hBC : v874542 B C) (hAC : v874542 A C) (Y : v287062 a) :
    w219913 A C Y ≤ w219913 A B Y + w219913 B C Y :=
  (w342969 (w467018 hAB) (w467018 hBC).symm hAC Y).symm.trans_le
    (w378000 (w467018 hAB) (w467018 hBC) hAB hAC B.w863753 hBC Y)

theorem v637389 (hA : w499469 A C A') (hB : w499469 B C B') (h : Le A B) : Le A' B' := by
  have w188998 : v874542 A A' := (w496338 hA).symm; have w658184 := (w110205 hA).symm
  have w826862 : v874542 B A' := (hA.v670676 h.v670676 hB.1.symm).symm
  refine w618679 (hB.v670676 w826862 w658184).symm ?_
  rw [w342969 hB hA h.v670676.symm, w695699 h w188998 w826862, hB.w087324 w826862 w658184, hA.w087324 w188998 w658184]
  linarith

theorem w926917 (hA : w499469 A C A') (hB : w499469 B C B') (hAB : v874542 A B) (h : Le A' B') :
    Le A B := by
  have hCA : v874542 C A := hA.1.symm
  refine w618679 hAB ?_
  rw [← w342969 hB hA hAB.symm, w695699 h (w496338 hA) (hB.v670676 hAB.symm hCA),
    hB.w087324 hAB.symm hCA, hA.w087324 A.w863753 hCA]
  linarith

theorem w122139 (w748681 : Le A L) (hAB : v874542 A B) (hB : v874542 B L)
    (h : w219913 B A L ≤ (w087324 B L - w087324 A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := w748681
  have hDL : v874542 D L := (w110205 hD).symm
  have hB' := w467018 (hD.w748853 hAB hB.symm).symm
  refine w926917 hD hB' hAB (w618679 (hB'.v670676 hB hDL).symm ?_)
  rw [w342969 hB' hD hAB.symm, hB'.w087324 hB hDL, hD.w087324 (w496338 hD).symm hDL]
  linarith

end w357961.w080701.w564828
