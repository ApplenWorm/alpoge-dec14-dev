import P.M49747
import P.M47489
import P.M86612
import P.M95102
import P.M79698

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w439130.w705092.w738162

open w439130.w705092.w151119.w438592.w643926 w092378
open w438592.w225677.w654023 w438592.w225677.w533716

private def w586126 (s : ℂ) : v758082 →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then w583739 s h.1 h.2 else w583739 (1 / 2) (by norm_num) (by norm_num)

private lemma w585345 {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : v758082) :
    w586126 s y = w021680 y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [w586126, h.1, h.2, w032054]

theorem w353407 : w225677 := by
  refine ⟨v758082, w586126, fun f hf => w010071 f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => w693793 hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun w029106 => ?_, fun hneg => ?_⟩
  · rw [w585345 hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => w263397.w517615 f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [w585345 hs]
    have hd := w263397.v691828 f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact w585345 ht f
  · have w713276 : f.1 ≠ 0 := fun h => w029106 (Subtype.ext h)
    refine (w414623 f.2 w713276).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← w585345 hs f]
    exact hs0
  · refine (w743436 f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact w585345 ⟨hs, h0⟩ f

end w439130.w705092.w738162
