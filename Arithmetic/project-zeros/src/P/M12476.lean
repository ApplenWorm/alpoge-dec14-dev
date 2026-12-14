module

public import P.M40236
import P.M25131
import P.M73990
import P.M19620
import P.M73340
import P.M28661
import P.M12605
import P.M10674

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w587482
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535547

theorem w124233 (h : Ext L) (g : w354531 v642603) {y : h.W.M.F} {δ R : ℝ} (hy : w510657 y δ R) :
    w510657 (h.W.v481252 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w058570.w372066, w058570.w372066, ← h1 a]
  · rw [w058570.w372066, h2]; simp
  · rw [w058570.w372066, h3 a ha]; simp

theorem w790042 {h : Ext L} {I : Finset v642603} {y z : h.W.M.F} (hy : w964890 I y) (hz : w964890 I z) :
    w964890 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [w058570.v050755] at e e' ⊢
  rw [w058570.w648701, e, e']

def w321673 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) : w055296 S :=
  ⟨s, fun _ => v887503.o, fun p => (S p).v485645.w464316⟩

theorem w212941 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L))
    (y : h.W.M.F) : (w321673 S s).w878712 y = w357067 S s y := by
  simp only [w055296.w878712, w357067, w321673]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y v887503.o = 0 := (S p).v485645.w206923 y
  rw [e, add_zero]

end w535547

theorem v863677 {h : v166225 L} {w809109 : ℝ} (hB : h.w292158 w809109) {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p)
    (s : Finset (v921748 L)) {w : h.W.M.F} {I : Finset v642603} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.w152852 w) (hI : w964890 I w) (hM : w510657 w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset v642603), h.w152852 w' ∧ w964890 I' w' ∧ w510657 w' δ (2 * r) ∧
      w357067 S s w' ≤ 2 * w357067 S s w + w809109 * r * Real.log (2 * r / δ) ∧
      w225675 (w962033 w') ≤ 2 * w225675 (w962033 w) ∧ w225675 w' ^ 2 ≤ 2 * w225675 w ^ 2 + 2 * w225675 (w962033 w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := w070184 I I
  have hud : g • w = h.W.v481252 g w := w058570.v050755 h.W g w
  have huF : h.w152852 (g • w) := hud ▸ h.toExt.w931878 g hw
  have w450696 : w510657 (g • w) δ r := hud ▸ w535547.w124233 h.toExt g hM
  have w560246 : w964890 I₂ (g • w) := by
    have e := w964890.w800454 (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have w084702 : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : w962033 (g • w) = w962033 w := (h.toExt.w021369 w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.w939227 hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact w535547.w790042 (hI.mono Finset.subset_union_left) (w560246.mono Finset.subset_union_right)
  · rw [two_mul]
    exact w510657.box hδ hM w450696
  · have w046396 := w379801.w821807 (w535547.w321673 S s) hB hδ hδr hw huF hM w450696
    rw [w535547.w212941, w535547.w212941, w535547.w212941] at w046396
    have hh : h.v319926 (g • w) = h.v319926 w := by rw [hud]; exact h.toExt.w828727 g hw
    have hu : w357067 S s (g • w) = w357067 S s w := by
      simp only [w357067, hh, (S _).w926947]
    linarith
  · rw [(h.toExt.w021369 w (g • w) 1 g).2.1, hpu]
    have e := w909958 (w962033 w) (w962033 w)
    rw [w206583] at e
    nlinarith [w603083 (w962033 w ⊞₂ w962033 w), w603083 (w962033 w)]
  · have w728137 := h.toExt.v586606 I I₂ w084702 w w (g • w) (g • w) hI hI w560246 w560246
    have w247376 : w225675 (g • w) ^ 2 = w225675 w ^ 2 := by
      rw [← w206583, ← w206583, hud, w058570.w808764]
    have hip : w530770 w (g • w) = w225675 (w962033 w) ^ 2 := by rw [w728137.2.1, hpu, w206583]
    rw [w909958, w247376, hip]
    linarith

end w920300.w379801.w587482
