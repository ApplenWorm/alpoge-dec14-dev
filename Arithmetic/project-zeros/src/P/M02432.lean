module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w132349 {w : w883580.Field.v690086.w178017 L} {c₁ c c' : ℕ} (h : w987030 L w c₁ c) (hc : c ≤ c') :
    w987030 L w c₁ c' := by
  intro β sc g hW a q w190203 hst hon w350689 hq w679150
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w292249 : w.w819806 c sc g sc.T := w883580.Field.v690086.w178017.w819806.w635123 w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have h1 := sc.ω.w654244
    rw [w713276, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.w694196 P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g w292249 a q hst hon w350689 hq' w679150
  have w236722 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.w252960, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono w236722,
    hy.ht.trans (mul_le_mul_of_nonneg_left w236722 (by linarith))⟩, hd⟩

end w920300.w953319
