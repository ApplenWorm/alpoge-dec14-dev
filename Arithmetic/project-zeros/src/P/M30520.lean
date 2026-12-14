module

public import P.M14894
public import P.M44821
public import P.M93060
public import P.M87682
public import P.M91284
public import P.M45105
public import P.M00188
public import P.M26432
public import P.M88122
public import P.M17602
public import P.M06609

@[expose] public section

noncomputable section

namespace w920300.w196431.w706345

open MeasureTheory Set
open w357961 w357961.w903466 w357961.w080701 w883580.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L}

theorem w838812 {cp : v916385 h.toExt} (S : w379801 h cp p) {x z : h.W.M.F} (hxz : x.v463997 = z.v463997)
    {v : h.W.M.F} {R : ℝ} (w573381 : w560912.v804745 v R) (hfin : (range v.step).Finite) :
    w530770 (S.v040221 x) (S.v040221 v) - w530770 (S.v040221 z) (S.v040221 v) =
      ∫ a, (w530770 (w560912.v777704 (S.res.red (v.step a))) (S.v040221 x) - w530770 (w560912.v777704 (S.res.red (v.step a))) (S.v040221 z)) := by
  have w978027 : (S.v040221 x).v463997 = x.v463997 := (S.res.w194888 x).1
  have w917482 : (S.v040221 z).v463997 = z.v463997 := (S.res.w194888 z).1
  have hanti : Antitone (S.v040221 v).step := (S.v040221 v).anti
  have hfr : (range (S.v040221 v).step).Finite := by
    have : range (S.v040221 v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.w345391]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.v040221 v).step a = ⊤ := fun a ha => by
    rw [w507421.w345391, w573381.low a ha]; exact S.res.w771813
  have high : ∀ a ≥ R + 1, (S.v040221 v).step a = ⊥ := fun a ha => by
    rw [w507421.w345391, w573381.high a (by linarith)]; exact w507421.w516836 S.res
  have w674330 := w053885 hanti hfr low high (fun T => w530770 (w560912.v777704 T) (S.v040221 x))
    (by simp only [w560912.w390320, w468558])
  have w399631 := w053885 hanti hfr low high (fun T => w530770 (w560912.v777704 T) (S.v040221 z))
    (by simp only [w560912.w390320, w468558])
  rw [w044525 (S.v040221 x), w044525 (S.v040221 z), w560912.w911232 (S.v040221 v) (S.v040221 x),
    w560912.w911232 (S.v040221 v) (S.v040221 z), w560912.w581256 w674330, w560912.w581256 w399631,
    ← integral_sub w674330 w399631]
  congr 1
  funext a
  simp only [w507421.w345391, w560912.w259590, w978027, w917482, hxz]
  split_ifs <;> ring

theorem w776518 {cp : v916385 h.toExt} (S : w379801 h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : w560912.v804745 w R) (hxz : x.v463997 = z.v463997) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.v885041 (w560912.v777704 (w.step a))) ≤ S.b z (S.v885041 (w560912.v777704 (w.step a))) + c) :
    w530770 (S.v040221 x) (S.v040221 w) ≤ w530770 (S.v040221 z) (S.v040221 w) + 2 * R * c := by
  have w944736 : v296260 (S.R.Sub Unit) = 1 := by rw [w322504.w948958]; exact S.res.w955167
  have hmM : v296260 (h.W.M.Sub Unit) = 1 := S.v485645.w136977
  have w978027 : (S.v040221 x).v463997 = x.v463997 := (S.res.w194888 x).1
  have w917482 : (S.v040221 z).v463997 = z.v463997 := (S.res.w194888 z).1
  have hχ : ∀ a, w530770 (w560912.v777704 (S.res.red (w.step a))) (S.v040221 x) -
      w530770 (w560912.v777704 (S.res.red (w.step a))) (S.v040221 z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.w771813, w560912.w259590, w560912.w259590, w978027, w917482, hxz, sub_self]; exact hc
    · rw [hb, w507421.w516836, w560912.w390320, w468558, w468558, sub_self]; exact hc
    have e1 := w379801.w525306 S.res x (w.step a)
    have e2 := w379801.w525306 S.res z (w.step a)
    change S.w683382.v485645.b x (S.w683382.v485645.v885041 (w560912.v777704 (w.step a))) ≤
      S.w683382.v485645.b z (S.w683382.v485645.v885041 (w560912.v777704 (w.step a))) + c at s
    rw [e1, e2, w560912.w401340 w944736, w560912.w401340 w944736] at s
    change w530770 (S.v040221 x) _ - (S.v040221 x).v463997 * _ ≤ w530770 (S.v040221 z) _ - (S.v040221 z).v463997 * _ + c at s
    rw [w978027, w917482, hxz, w044525 (S.v040221 x), w044525 (S.v040221 z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := w225675 x + w225675 z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := w603083 x; have := w603083 z; positivity
  set δ : ℝ := ε / K with w930953
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.v189190 δ 0 hδ with w826706
  have w573381 : w560912.v804745 v (R + δ) := hw.v189190 hδ
  have hfin : (range v.step).Finite := hw.w375817 hδ
  have w424931 : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := w838812 S hxz w573381 hfin
  have J := w560912.v804745.w234376 w573381 (by positivity) hfin
    (fun T => w530770 (w560912.v777704 (S.res.red T)) (S.v040221 x) - w530770 (w560912.v777704 (S.res.red T)) (S.v040221 z))
    (by simp only [w507421.w516836, w560912.w390320, w468558, sub_self])
    (by simp only [S.res.w771813, w560912.w259590, w978027, w917482, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := w424931 a; rw [hb]; exact hχ b)
  have hd : dist (S.v040221 w) (S.v040221 v) ≤ δ := by
    refine (S.res.w429674 w v).trans ?_
    have := w560912.w927665.w756577 hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := w883580.w000746 (S.v040221 w) (S.v040221 v) (S.v040221 x)
  have w079641 := w883580.w000746 (S.v040221 v) (S.v040221 w) (S.v040221 z)
  rw [dist_comm] at w079641
  rw [(S.res.w194888 x).2] at l1
  rw [(S.res.w194888 z).2] at w079641
  rw [w044525 (S.v040221 x) (S.v040221 w), w044525 (S.v040221 z) (S.v040221 w)]
  rw [w044525 (S.v040221 x) (S.v040221 v), w044525 (S.v040221 z) (S.v040221 v)] at I
  have hx0 := w603083 x
  have w333658 := w603083 z
  have m1 : dist (S.v040221 w) (S.v040221 v) * w225675 x ≤ δ * w225675 x := mul_le_mul_of_nonneg_right hd hx0
  have w066881 : dist (S.v040221 w) (S.v040221 v) * w225675 z ≤ δ * w225675 z := mul_le_mul_of_nonneg_right hd w333658
  have w790760 : δ * K = ε := by rw [w930953]; field_simp
  have : δ * w225675 x + δ * w225675 z + 2 * δ * c ≤ ε := by
    rw [← w790760, hK]; nlinarith
  nlinarith [I, J]

end w920300.w196431.w706345
