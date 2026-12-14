module
public import P.M25131
import P.M88990
import P.M96917
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701

namespace w357822
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w187404 {y : h.W.M.F} {R R' δ : ℝ} {I : Finset v642603} (hδ : 0 < δ) (hy : h.w152852 y)
    (hR : w032032 y R) (hR' : R + 2 * δ ≤ R') (hI : w964890 I y) :
    ∃ w : h.W.M.F, h.w152852 w ∧ w510657 w δ R' ∧ w964890 I w ∧ h.v319926 w ≤ h.v319926 y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.w277124 hy hδ
  have hm : v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have hW : y.v804745 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := w560912.w558228 hδ hW hθ
  have hfin : h.w152852 ((y.v189190 δ θ hδ).v933416 (-θ)) := by
    simpa using h.w178366 1 (-θ) (h.w717532 hδ hy)
  refine ⟨(y.v189190 δ θ hδ).v933416 (-θ), hfin, hM.w336688 hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.v050755] at e ⊢
    rw [h.W.w136304]
    congr 1
    ext1
    funext a
    rw [h.W.w372066, w560912.w722726, ← h.W.w372066, e]
  · have e := h.w315560 1 (-θ) (y.v189190 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := w859841.w261769 (y.v189190 δ θ hδ) (-θ) 0
    have d2 := w560912.w756577 hδ y (θ := θ)
    rw [w560912.w352774, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) y
    rw [dist_comm (y.v189190 δ θ hδ) y] at this
    have w425588 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end w357822

end w883580.Field
