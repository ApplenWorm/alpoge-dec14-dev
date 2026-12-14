import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w308867 : w695735 := by
  intro hP hM hN hS hG hL L Ω F _ _ _ _ _ _ t ht hg C hg' hV p hp w844735
  obtain ⟨hka, hde, w611627, -⟩ := hN L Ω F t ht hg C
  obtain ⟨-, -, w795580⟩ := hM L Ω F t ht hg C
  obtain ⟨-, θ, -, -, hs, -⟩ := hP Ω F C.X
  obtain ⟨j, hj, c, hc, hF⟩ := hS Ω F C.X (hs hV) (10 ^ 6) (by omega)
  suffices h : v463997 p ≤ (1 + 1 / 1000) * C.w488808 by linarith [div_nonneg hde (by norm_num : (0 : ℝ) ≤ 1000)]
  refine hL (v463997 p) C.w488808 C.la (4 * w236986 Ω F ^ 2) j c hka hj fun ε hε => ?_
  obtain ⟨c', hc'⟩ := w611627 ε hε
  refine ⟨2 * |c'|, fun n => ?_⟩
  refine (hG L Ω F t ht hg C p hp w844735 (12 * n + c) (12 * n + 24) (n * j) _ _ (by omega) (by omega) (hF n)
    (hc' _ (by push_cast; omega)) (hc' _ (by push_cast; omega))).trans (add_le_add (le_of_eq ?_) ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [w795580 _ (by push_cast; omega)]
    push_cast
    ring
  · push_cast
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ε * (24 * n + c + 24) := by positivity
      nlinarith [neg_abs_le c']
    · nlinarith [le_abs_self c']

end w439130.w902588.v878938
