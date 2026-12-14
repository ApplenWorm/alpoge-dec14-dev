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
import P.M19347
import P.M88122
import P.M65838
import P.M52114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w497036
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L) {y z : h.W.M.F}

theorem w596072 : w357961.v296260 (h.W.M.Sub Unit) = 1 := w322504.w948958.trans h.W.mass

theorem w854693 (q : v921748 L) : w357961.v296260 ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  w322504.w948958.trans (h.A.res q.1.P).mass

theorem v758105 {X : Type*} [MetricSpace X] [w903466 X] (a b : X) :
    dist a b ^ 2 = w225675 a ^ 2 + w225675 b ^ 2 - 2 * w530770 a b := by
  unfold w530770; ring

theorem w887053 (q : v921748 L) (y z : h.W.M.F) :
    dist (h.w420401 q (y ⊞₂ z)) (h.w420401 q y ⊞₂ h.w420401 q z) ^ 2 +
        2 * (w530770 (h.w420401 q y).w219048 (h.w420401 q z).w219048 - w530770 y.w219048 z.w219048) =
      2 * (w225675 (h.w420401 q y ⊞₂ h.w420401 q z).w219048 ^ 2 -
        w530770 (h.w420401 q (y ⊞₂ z)).w219048 (h.w420401 q y ⊞₂ h.w420401 q z).w219048) := by
  have hW := w596072 h
  have hR := w854693 h q
  obtain ⟨m1, n1⟩ := w405325.w194888 h q y
  obtain ⟨w066881, w570428⟩ := w405325.w194888 h q z
  obtain ⟨w894543, w074350⟩ := w405325.w194888 h q (y ⊞₂ z)
  have mv : (h.w420401 q y ⊞₂ h.w420401 q z).v463997 = y.v463997 + z.v463997 := by rw [w560912.w115079, m1, w066881]
  have w383109 : (h.w420401 q (y ⊞₂ z)).v463997 = y.v463997 + z.v463997 := by rw [w894543, w560912.w115079]
  have w747348 := w539883.w909958 y z
  have w583709 := w539883.w909958 (h.w420401 q y) (h.w420401 q z)
  rw [n1, w570428] at w583709
  simp only [w560912.w401340 hR, w560912.w401340 hW, w560912.w643623 hR, mv, w383109, m1, w066881]
  rw [v758105, w074350, w747348]
  linear_combination -w583709

theorem w648851 (hy : h.w152852 y) (hz : h.w152852 z) {R : ℝ} (hR : 0 < R) :
    dist (h.w420401 p (y ⊞₂ z)) (h.w420401 p y ⊞₂ h.w420401 p z) ^ 2 +
        2 * (w530770 (h.w420401 p y).w219048 (h.w420401 p z).w219048 - w530770 y.w219048 z.w219048) = 8 * R * h.w046855 p y z R := by
  rw [w887053, v166225.w046855]
  field_simp
  ring

theorem w284318 (q : v921748 L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.w420401 q y) (h.w420401 q z) ^ 2 +
      2 * (w530770 (h.w420401 q y).w219048 (h.w420401 q z).w219048 - w530770 y.w219048 z.w219048) := by
  obtain ⟨m1, n1⟩ := w405325.w194888 h q y
  obtain ⟨w066881, w570428⟩ := w405325.w194888 h q z
  rw [w560912.w401340 (w854693 h q), w560912.w401340 (w596072 h), m1, w066881]
  unfold w530770
  rw [n1, w570428]
  ring

theorem w694894 (hy : h.w152852 y) (hz : h.w152852 z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.w046855 p y z R ∧
      dist (h.w420401 p (y ⊞₂ z)) (h.w420401 p y ⊞₂ h.w420401 p z) ^ 2 ≤ 8 * R * h.w046855 p y z R ∧
        dist y z ^ 2 ≤ dist (h.w420401 p y) (h.w420401 p z) ^ 2 + 8 * R * h.w046855 p y z R := by
  have e := w648851 h p hy hz hR
  have i := w982185.w934199 h p y z
  have d := w284318 h p y z
  have s := sq_nonneg (dist (h.w420401 p (y ⊞₂ z)) (h.w420401 p y ⊞₂ h.w420401 p z))
  have w376869 : 0 ≤ 8 * R * h.w046855 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 w376869, by linarith, by linarith⟩

theorem w079567 (hy : h.w152852 y) : 0 ≤ h.v319926 y := by
  unfold Ext.v319926
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.w587097 _ (hy.2 a)

theorem w173499 (hy : h.w152852 y) (hz : h.w152852 z) : h.w152852 (y ⊞₂ z) :=
  ⟨w560912.w372661 hy.1 hz.1, w560912.w534752 (𝒟 := {U | h.W.v968609 U})
    (fun s hs hsub => w322504.w060036 hs hsub) (fun s hs hsub => w322504.w297200 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem w779094 {x : h.W.M.F} {δ r S : ℝ} (hx : w322661 x δ r) (hr : r ≤ S) : w510657 x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def w079723 : h.v001272 := ⟨∅, fun _ => v887503.o, fun q => (h.v485645 q).w464316⟩

theorem w038400 (x : h.W.M.F) : h.w664959 (w079723 h) x = h.v319926 x := by
  simp [v166225.w664959, w079723]

theorem w334004 {w809109 : ℝ} (hB : h.w292158 w809109) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : v921748 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.w152852 (y' ⊞₂ z') ∧ w032032 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.v319926 (y' ⊞₂ z') ≤ B + B' + w809109 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (v921748 L), ∑ q ∈ T, f q * h.w866283 q ≤ B + B' + w809109 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.w420401 q (y' ⊞₂ z')) (h.w420401 q y' ⊞₂ h.w420401 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.w420401 q y') (h.w420401 q z') ^ 2 + 8 * S * f q := by
  have hW := w596072 h
  have w221876 : 0 ≤ R := hy.range.v827238 hW
  have hS : 0 < S := by linarith
  obtain ⟨y', w971534, my, w722735, w738747, -⟩ := w553956.v189190 hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', w001209, w646542, w285409, w833574, -⟩ := w553956.v189190 hz hδ (le_refl (R' + 2 * δ))
  have fb := w173499 h w971534 w001209
  have key : ∀ s : Finset (v921748 L), h.v319926 (y' ⊞₂ z') + ∑ q ∈ s, h.w866283 q * h.w046855 q y' z' S ≤
      h.v319926 y' + h.v319926 z' + w809109 * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) w971534 w001209 (w779094 h my hR) (w779094 h w646542 hR')
      (w079723 h) s (by intro _ _ _ hq; simp [w079723] at hq)
    simpa only [w038400] using k
  refine ⟨y', z', fun q => h.w046855 q y' z' S, w738747, w833574, fb, ?_, ?_, fun q => (w694894 h q w971534 w001209 hS).1,
    ?_, fun q => (w694894 h q w971534 w001209 hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box w646542.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := w079567 h fb
    have e : ∑ q ∈ T, h.w046855 q y' z' S * h.w866283 q = ∑ q ∈ T, h.w866283 q * h.w046855 q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end w883580.Field.w497036
