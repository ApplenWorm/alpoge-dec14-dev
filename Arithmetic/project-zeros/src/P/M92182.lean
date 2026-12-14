module
public import P.M09698
public import P.M08298
public import P.M30703
import P.M80661
import P.M26407
import P.M62551
import P.M88747
import P.M30734
import P.M50030
import P.M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w228892

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

theorem w404804 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((v477383.w145985 1 y).Y X) ^ 2 ≤ w530770 (y.Y X) ((v477383.w145985 1 y).Y X) := by
  show w225675 (v036057 w.A.tow058570 1 (y.Y X)) ^ 2 ≤ w530770 (y.Y X) (v036057 w.A.tow058570 1 (y.Y X))
  have hfX : v050344 X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hfw : v050344 X (v036057 w.A.tow058570 1 (y.Y X)) := w250583 hX.1 hfX 1
  have w607536 : w406324 (v036057 w.A.tow058570 1 (y.Y X)) := v050344.w982659 hfw hX.1
  have hpc := w304560 (w140289 X).1 (w140289 X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.v480196 w.A.tow058570)
  have w503105 : w530770 (y.Y X ⊞₂ (1 : ℝ≥0) • B.v480196 w.A.tow058570) (v036057 w.A.tow058570 1 (y.Y X)) =
      w225675 (v036057 w.A.tow058570 1 (y.Y X)) ^ 2 := by
    rw [w705388 hB hfX 1]
    exact hpc.2.1
  have w825371 : B.v480196 w.A.tow058570 ⊞₂ B.top w.A.tow058570 = 0 := by
    rw [w661912]
    exact w036615.w224517 B
  have hp : w478944 (B.v480196 w.A.tow058570) (B.top w.A.tow058570) (y.Y X) := by
    have h := w352282.w044284 (W := w.A.tow058570) (w352282.w576648 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (w478944.w920465 w825371 hp 0 1).2
  rw [zero_add, w903466.v720974, w903466.w360789] at hsplit
  have w936847 : 0 ≤ w530770 (w851296 w.A.tow058570 X) (v036057 w.A.tow058570 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary w131897)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : w369767 (e ∘ X) := w369767.comp hX (w080701.w546029 e)
    have hF : w851296 w.A.tow058570 X = w851296 w.A.tow058570 (e ∘ X) :=
      w715882 (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact w398690 w236607 w291415 hX' w607536
  have hb := w828581 (v036057 w.A.tow058570 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.v480196 w.A.tow058570)
    ((1 : ℝ≥0) • B.top w.A.tow058570)
  rw [hsplit, w044525 _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.v480196 w.A.tow058570), w503105,
    w044525 _ ((1 : ℝ≥0) • B.top w.A.tow058570), w126598, w036615.Is.top (W := w.A.tow058570) hB,
    w044525 _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg w936847]

end w920300.Filter.w228892
