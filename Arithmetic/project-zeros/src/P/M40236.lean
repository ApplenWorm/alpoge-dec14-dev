module

public import P.M97387
import P.M25131
import P.M13953

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt}

namespace w559242

theorem w790042 {I : Finset v642603} {y z : h.W.M.F} (hy : w964890 I y) (hz : w964890 I z) :
    w964890 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [w058570.v050755] at e e' ⊢
  rw [w058570.w648701, e, e']

theorem w323305 (g : w354531 v642603) {y : h.W.M.F} {δ R : ℝ} (hy : w510657 y δ R) : w510657 (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [w058570.v050755]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w058570.w372066, w058570.w372066, h1 a]
  · rw [w058570.w372066, h2, map_top]
  · rw [w058570.w372066, h3 a ha, map_bot]

theorem w178366 (g : w354531 v642603) {y : h.W.M.F} (hy : h.w152852 y) : h.w152852 (g • y) := by
  rw [w058570.v050755]
  exact Ext.w931878 h.toExt g hy

end w559242

theorem w821807 {S : ∀ p : v921748 L, w379801 h c p} (ν : w055296 S) {w809109 : ℝ} (hB : h.w292158 w809109) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (w899938 : δ ≤ R) (hy : h.w152852 y) (hz : h.w152852 z) (w167360 : w510657 y δ R)
    (w926280 : w510657 z δ R) : ν.w878712 (y ⊞₂ z) ≤ ν.w878712 y + ν.w878712 z + w809109 * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.w152852.w590214 hy
  obtain ⟨J, w513829⟩ := Ext.w152852.w590214 hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : w964890 (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : w964890 (I ∪ J) z := w513829.mono Finset.subset_union_right
  choose n w143865 hnb using fun p => (S p).link (ν.n p) (ν.w907786 p)
  let τ : h.v001272 := ⟨ν.supp, n, w143865⟩
  have key : ∀ w : h.W.M.F, h.w152852 w → w964890 (I ∪ J) w → h.w664959 τ (g • w) = ν.w878712 w := by
    intro w hw hwI
    have hh : h.v319926 (g • w) = h.v319926 w := by
      rw [w058570.v050755]; exact Ext.w828727 h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold w883580.Field.v166225.w664959 w055296.w878712
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.w866283 p * (h.v485645 p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.w866283 p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ w899938 (w559242.w178366 g hy) (w559242.w178366 g hz)
    (w559242.w323305 g w167360) (w559242.w323305 g w926280) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have w046396 : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [w058570.v050755, w058570.w648701]
  rw [w046396, key _ (Ext.w939227 h.toExt hy hz) (w559242.w790042 hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end w920300.w379801
