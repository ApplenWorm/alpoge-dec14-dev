module

public import P.M51426
import P.M10549
import P.M08187
import P.M52114
import P.M06609
import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431.w781907

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w866923 (h : Ext L) {z : h.W.M.F} (hz : z.v463997 = 0) {J : Finset v642603} (w513829 : w964890 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, w106374 z' ∧ w636320 z' ∧ w964890 J z' ∧ dist z z' ≤ ε := by
  have hm : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.v311397 A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((w357961.w560912.w927665.w805022 z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.v311397 A).w219048, w560912.w432460 hm _, ⟨A + |(z.v311397 A).v463997|, ?_⟩, ?_, ?_⟩
  · have hr := (w357961.w080701.w199992 A z).v933416 (-(z.v311397 A).v463997)
    rw [abs_neg] at hr
    exact hr
  · exact w883580.Field.w126253.w216893 (w883580.Field.w264774.w612943.w355429 w513829 A)
  · have h1 := w560912.w633724 hm z (z.v311397 A).w219048
    have h2 := w560912.w633724 hm z (z.v311397 A)
    rw [w560912.w549154 hm, w560912.w432460 hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.v311397 A).w219048 ^ 2 ≤ dist z (z.v311397 A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.v311397 A).v463997)]
    nlinarith [dist_nonneg (x := z) (y := (z.v311397 A).w219048), dist_nonneg (x := z) (y := z.v311397 A)]

end w920300.w196431.w781907
