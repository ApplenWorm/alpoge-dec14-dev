module

public import P.M06661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580

theorem w249047 {ce c : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : w665743.w864537 ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.w712866
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.w654244
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have w108215 : sc.lo ≤ sc.Y := le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.w406919 w108215)) hs.w771002

end w920300.v599355
