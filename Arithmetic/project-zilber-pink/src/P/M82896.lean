module
public import P.M33057
public import P.M76334
import P.M00188
import P.M99878
import P.M45441

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w196591 (w : w178017 L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.w152852 u ∧ w322661 u δ R' ∧ w.v319926 u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.v463997| ≤ 2 * δ ∧
      w038385 (2 * δ) u y := by
  have hm : v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
  obtain ⟨θ, ⟨w965683, w801081⟩, hD⟩ := w.w277124 h.fin hδ
  have w424931 : ∀ a, ((y.v189190 δ θ hδ).v933416 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [w560912.w328518, w560912.w722726]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨w554964, w700341⟩ := h.fin
  obtain ⟨hyT, w310462⟩ := h.range
  have hdist : dist ((y.v189190 δ θ hδ).v933416 (-θ)) y ≤ 2 * δ := by
    have hr := w560912.w756577 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.v189190 δ θ hδ).v933416 (-θ)) y
        ≤ dist ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) + dist (y.v189190 δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.v189190 δ θ hδ) := by
          rw [w560912.w287306 hm, dist_comm (y.v189190 δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg w965683]
          exact add_le_add w801081.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.v189190 δ θ hδ).v933416 (-θ), ⟨w554964.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (w424931 a).symm⟩
  · rw [w424931 a]
    exact w700341 _
  · rw [w424931 a, w424931 (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [w424931]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [w424931]
    exact w310462 _ (by linarith [hlo a])
  · have e := w.w315560 1 (-θ) (y.v189190 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := w560912.w869930 hm ((y.v189190 δ θ hδ).v933416 (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [w424931 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end w883580.Field.v690086
