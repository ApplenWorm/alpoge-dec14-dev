module

public import P.M44821
public import P.M10674
public import P.M28661
public import P.M94734
public import P.M73990

@[expose] public section

noncomputable section

namespace w920300.w196431.w806347

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431 w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w554178 (h : Ext L) {I J : Finset v642603} {y z : h.W.M.F} (hy : w964890 I y)
    (w513829 : w518530 J) (hz : w964890 J z) : |w530770 ((w590413 h).φ y) z| ≤ w225675 (w962033 y) * w225675 z := by
  haveI := h.w175832
  obtain ⟨g, hg⟩ := w905444 (w203095 h) I
  have hc : (w590413 h).φ y = g • y := hg y hy
  have w372514 : w964890 (I.image (v642603.v602423 0)) ((w590413 h).φ y) := w166595 (w203095 h) hy
  have hd : Disjoint (I.image (v642603.v602423 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact w513829 _ hn' m rfl
  have hip := (h.v586606 _ _ hd _ _ _ _ w372514 w372514 hz hz).2.1
  rw [hip, hc, (w406459 g y).1]
  calc |w530770 (w962033 y) (w962033 z)| ≤ w225675 (w962033 y) * w225675 (w962033 z) := w903466.w248048 _ _
    _ ≤ w225675 (w962033 y) * w225675 z :=
      mul_le_mul_of_nonneg_left (v155653.w336074 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 z)
        dist_nonneg

theorem w541411 (h : Ext L) : w225675 (w962033 (0 : h.W.M.F)) = 0 :=
  le_antisymm ((v155653.w336074 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end w920300.w196431.w806347
