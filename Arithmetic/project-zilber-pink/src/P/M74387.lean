module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M68618
public import P.M14591
public import P.M14974
public import P.M28661
public import P.M27058
public import P.M69642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w412224 {w809109 : ℝ} {m0 : ℕ} (hL : v602443 h w809109 m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset v642603}
    (hy : h.IsRat y R B) (hI : w964890 I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset v642603), Disjoint J I₀ ∧ h.w152852 y' ∧ w510657 y' δ (w809109 * R + 2) ∧
      w964890 (I ∪ J) y' ∧ w225675 (w962033 y') ≤ 3 * δ ∧ dist y' y ≤ w809109 * w225675 (w962033 y) + 3 * δ ∧
      h.v319926 y' ≤ B + w809109 * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.v001272, h.w664959 ν y' ≤ h.w664959 ν y + w809109 * R * Real.log (2 * R / δ) +
        (w809109 * w225675 (w962033 y) + 3 * δ) * h.w606687 ν := by
  obtain ⟨y₁, J, w513829, hI₁, hr₁, hd₁, hp₁, w731726⟩ := hL.w265918 y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, w631577, w777156, hwI, w291673, w721472⟩ :=
    w357822.w187404 h.toExt (R' := w809109 * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, w513829, w631577, w777156, hwI, ?_, ?_, ?_, ?_⟩
  · have := w849039.w188791 w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact w291673.trans this
  · intro ν
    have w082701 := w874321 h ν
    have hb := w799140 h ν w y₁
    have w188873 : h.w664959 ν w = h.v319926 w - w228578 ν w := rfl
    have w215061 : h.w664959 ν y₁ = h.v319926 y₁ - w228578 ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.w606687 ν ≤ 2 * δ * h.w606687 ν :=
      mul_le_mul_of_nonneg_right w721472 w082701
    have h2 : dist y₁ y * h.w606687 ν ≤ (w809109 * w225675 (w962033 y) + δ) * h.w606687 ν :=
      mul_le_mul_of_nonneg_right hd₁ w082701
    have h3 := w731726 ν
    rw [w188873]
    nlinarith

end w883580.Field.v690086.w456370
