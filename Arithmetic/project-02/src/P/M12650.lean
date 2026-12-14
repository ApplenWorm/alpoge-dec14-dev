import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w589348 : w021379 := by
  intro hm hL hE hT L Ω F _ _ _ _ _ _ t ht X b hg p hp a a' i ha' ha hF
  obtain ⟨S, M, hM, hB, hp⟩ := hp
  have h2 : (2 : ℤ) ≤ a := by omega
  have h2' : (2 : ℤ) ≤ a' := by omega
  obtain ⟨r, e, c, hl, hs⟩ := hL L Ω F t ht hg X b S M hM a a' i h2 h2' hF
  rw [hs]
  have hw : (0 : ℝ) ≤ ((i * (i - a) : ℕ) : ℝ) / 2 := by positivity
  have hpos : ∀ β ∈ S.w076362, 0 < M.v113546 β := fun β hβ => (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  have h0 : 0 ≤ ∑ l, w553964 (b.1 (c l)) := Finset.sum_nonneg fun l _ => w847496 (hl.size l).2
  by_cases hi : i ≤ a
  · simpa [Nat.sub_eq_zero_of_le hi] using h0
  have hi' : a ≤ i := by omega
  have hc : ((i * (i - a) : ℕ) : ℝ) = i * (i - a) := by push_cast [hi']; ring
  have w773225 : (3 : ℝ) ≤ a' := by exact_mod_cast ha'
  have w824370 : (a' : ℝ) ≤ a := by exact_mod_cast ha
  have w802658 : (0 : ℝ) ≤ i := by positivity
  rcases hp with ⟨τ, hτ, hd, hp⟩ | ⟨β, hβ, h1, hd, hp⟩
  · refine le_trans ?_ (hE L Ω F t ht hg X b S M hM hB a a' i r e c τ (by omega) (by omega) hl hτ hd)
    have hP : 0 ≤ ∑ β ∈ S.w076362, (2 * τ β - τ β ^ 2) * M.v113546 β / 2 := Finset.sum_nonneg fun β hβ => by
      have := hτ β
      have h' := (hpos β hβ).le
      have : 0 ≤ 2 * τ β - τ β ^ 2 := by nlinarith [this.1, this.2]
      positivity
    refine (mul_le_mul_of_nonneg_right hp hw).trans (mul_le_mul_of_nonneg_left ?_ hP)
    rw [hc]
    nlinarith
  · refine le_trans ?_ (hT L Ω F t ht hg X b S M hM hB β hβ h1 hd a a' i r e c h2 h2' hl)
    refine (mul_le_mul_of_nonneg_right hp hw).trans ?_
    rw [hc]
    push_cast
    have := mul_nonneg (mul_nonneg w802658 (hpos β hβ).le) (by linarith : (0 : ℝ) ≤ 3 * a - a')
    nlinarith

end w439130.w902588.v878938
