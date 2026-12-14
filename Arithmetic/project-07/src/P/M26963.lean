module
public import P.M76883

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628
open MeasureTheory w439130.V.w618655

namespace w880562

theorem w801430 (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end w880562

theorem w420946 (hK : w514624) (hR : w436427) (hT : w930256)
    (hC : w913195) : w880562 := by
  intro G G' hG w725415 n N hN a
  have hbound := hK _ (hR G w725415)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [w880562.w801430] at h
  rw [hT]
  refine h.trans ?_
  unfold w761888
  gcongr
  exact hC G G' hG n

end w439130.w979832.w424628
