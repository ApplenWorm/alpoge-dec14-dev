module
public import P.M52273
public import P.M59638
public import P.M90161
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

open Classical in
theorem v113546 {w809109 : ℝ} {m0 : ℕ} (hL : v602443 h w809109 m0) (ν : h.v001272) {P₁ P₂ : Finset (v921748 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {w421579 y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (w899938 : δ ≤ R₁) (w427920 : h.w152852 w421579) (w971534 : h.w152852 y₁) (w511031 : h.w152852 f₁) (w548667 : h.w152852 (w421579 ⊞₂ y₁))
    (w542968 : w510657 w421579 δ R₁) (my : w510657 y₁ δ R₁) (w187845 : w510657 f₁ δ R₁) (mp : w510657 (w421579 ⊞₂ y₁) δ R₁)
    (hE : h.v319926 w421579 - m ≤ h.v319926 ((w421579 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (w809109 * R₁ * Real.log (2 * R₁ / δ)) - w228578 ν w421579 + h.w664959 ν y₁ +
      ∑ p ∈ P₁, h.w866283 p * (h.v485645 p).b (w421579 ⊞₂ y₁) (ν.n p) +
      (h.v319926 f₁ - ∑ p ∈ P₂, h.w866283 p * (h.v485645 p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.w866283 p * (h.v485645 p).b ((w421579 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box w421579 y₁ δ R₁ hδ w899938 w427920 w971534 w542968 my ν ∅ (by simp)
  have h2 := hL.box (w421579 ⊞₂ y₁) f₁ δ R₁ hδ w899938 w548667 w511031 mp w187845
    (⟨P₂, ν.n, ν.w907786⟩ : h.v001272) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [v166225.w664959, w228578, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end w883580.Field.v690086.w456370
