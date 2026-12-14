module
public import P.M90161
import P.M83406
import P.M68759
import P.M36691
import P.M26432
import P.M46035
import P.M27479
import P.M61309
import P.M53282
import P.M12889

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem w141334 (hy : h.w152852 y) : Integrable fun a => h.w445346 (y.step a) := w553956.w141334 h hy

theorem w488754 (hy : h.w152852 y) : 0 ≤ h.v319926 y := w553956.w488754 h hy

theorem w973360 : h.v319926 0 = 0 := w553956.w973360 h

theorem w828727 (g : w354531 v642603) (hy : h.w152852 y) : h.v319926 (h.W.v481252 g y) = h.v319926 y := w553956.w828727 h g hy

theorem w315560 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.v319926 ((ξ • y).v933416 c) = ξ * h.v319926 y :=
  w553956.w315560 h ξ c y

theorem w277124 (hy : h.w152852 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.v319926 (y.v189190 δ θ hδ) ≤ h.v319926 y := w553956.w277124 h hy hδ

theorem w557188 (hy : h.w152852 y) (a : ℝ≥0) : h.v319926 (y.v311397 a) ≤ h.v319926 y := w553956.w557188 h hy a

theorem w931878 (g : w354531 v642603) (hy : h.w152852 y) : h.w152852 (h.W.v481252 g y) := w553956.w931878 h g hy

theorem w178366 (ξ : ℝ≥0) (c : ℝ) (hy : h.w152852 y) : h.w152852 ((ξ • y).v933416 c) := w553956.w178366 h ξ c hy

theorem w717532 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.w152852 y) : h.w152852 (y.v189190 δ θ hδ) := w553956.w717532 h hδ hy

theorem w646480 (a : ℝ≥0) (hy : h.w152852 y) : h.w152852 (y.v311397 a) := w553956.w646480 h a hy

theorem w939227 (hy : h.w152852 y) (hz : h.w152852 z) : h.w152852 (y ⊞₂ z) := w553956.w939227 h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  w553956.mono hr hR hB

theorem v665726 : h.IsRat 0 0 0 := w553956.v665726

theorem v481252 (hr : h.IsRat y R B) (g : w354531 v642603) : h.IsRat (h.W.v481252 g y) R B := w553956.v481252 hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := w553956.smul hr c

theorem w219048 (hy : h.w152852 y) (hR : w032032 y R) : h.IsRat y.w219048 (R + |y.v463997|) (h.v319926 y) := w553956.w219048 hy hR

theorem v311397 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.v311397 a).w219048 (a + |(y.v311397 a).v463997|) B := w553956.v311397 hr a

theorem v189190 (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.w152852 w ∧ w322661 w δ R' ∧ h.v319926 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.v463997| ≤ 2 * δ :=
  w553956.v189190 hr hδ hR

end IsRat

end Ext

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L) {y z : h.W.M.F}

theorem w925127 (g : w354531 v642603) (y : h.W.M.F) : h.w420401 p (h.W.v481252 g y) = (h.A.res p.1.P).v481252 g (h.w420401 p y) :=
  w405325.w925127 h p g y

theorem w194888 (y : h.W.M.F) : (h.w420401 p y).v463997 = y.v463997 ∧ w225675 (h.w420401 p y) = w225675 y :=
  w405325.w194888 h p y

theorem w586893 (y z : h.W.M.F) : dist (h.w420401 p y) (h.w420401 p z) ≤ dist y z :=
  w405325.w586893 h p y z

theorem w570184 {δ R : ℝ} :
    (w032032 y R → w032032 (h.w420401 p y) R) ∧ (w322661 y δ R → w322661 (h.w420401 p y) δ R) :=
  w405325.w570184 h p

theorem w576876 (x : w142571 v642603) (hx : x.v818032) : h.w420401 p (h.W.F x) = (h.A.res p.1.P).F x :=
  w405325.w576876 h p x hx

theorem w275783 (g : w354531 v642603) (y : h.W.M.F) :
    (h.v485645 p).v885041 (h.W.v481252 g y) = (h.w167406 p).w640331 g ((h.v485645 p).v885041 y) :=
  w982185.w275783 h p g y

theorem w115964 (g : w354531 v642603) (z : h.W.M.F) (n : (h.v485645 p).T.tow738040.X) :
    (h.v485645 p).b (h.W.v481252 g z) ((h.w167406 p).w640331 g n) = (h.v485645 p).b z n :=
  w982185.w115964 h p g z n

theorem w153343 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    dist ((h.v485645 p).v885041 (h.W.F x)) ((h.v485645 p).v885041 (h.W.F x')) = dist (h.W.F x).w219048 (h.W.F x').w219048 :=
  w982185.w153343 h p hx hx'

theorem w099375 (y z : h.W.M.F) : w530770 y.w219048 z.w219048 ≤ (h.v485645 p).b y ((h.v485645 p).v885041 z) :=
  w982185.w099375 h p y z

theorem w934199 (y z : h.W.M.F) : w530770 y.w219048 z.w219048 ≤ w530770 (h.w420401 p y).w219048 (h.w420401 p z).w219048 :=
  w982185.w934199 h p y z

theorem w648851 (hy : h.w152852 y) (hz : h.w152852 z) {R : ℝ} (hR : 0 < R) :
    dist (h.w420401 p (y ⊞₂ z)) (h.w420401 p y ⊞₂ h.w420401 p z) ^ 2 +
        2 * (w530770 (h.w420401 p y).w219048 (h.w420401 p z).w219048 - w530770 y.w219048 z.w219048) = 8 * R * h.w046855 p y z R :=
  w497036.w648851 h p hy hz hR

theorem w334004 {w809109 : ℝ} (hB : h.w292158 w809109) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : v921748 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.w152852 (y' ⊞₂ z') ∧ w032032 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.v319926 (y' ⊞₂ z') ≤ B + B' + w809109 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (v921748 L), ∑ q ∈ T, f q * h.w866283 q ≤ B + B' + w809109 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.w420401 q (y' ⊞₂ z')) (h.w420401 q y' ⊞₂ h.w420401 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.w420401 q y') (h.w420401 q z') ^ 2 + 8 * S * f q :=
  w497036.w334004 h hB hy hz hδ hR hR'

end v166225

end w883580.Field
