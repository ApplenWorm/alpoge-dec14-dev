module
public import P.M05641
public import P.M05470
public import P.M59293
public import P.M49828
public import P.M92779
public import P.M82098
public import P.M40657
public import P.M08839
public import P.M91942
public import P.M59763

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v746408 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : v916385 w.toExt)
    (p : v921748 L) (S : w379801 w.tov166225 cp p) (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S),
    w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 (Q.us Q.D.c₀)) ≤
      w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + K * Q.w048350 ^ K * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := w627671 (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := w377589 (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := w359095 (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ w674330 w399631 w743383 w700772 w514551 w532452 w760360 w852352 N w771264 w340002 w743392 C w314678 w891766 cp p S Q
  have hj := h₁ w sc g c σ₀ w743383 w700772 N w340002 C cp p S Q
  set e : ℝ := (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.w487912])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.w960454]) _
  have w512847 : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.w048350 ^ k ≤ Q.w048350 ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.w589432 hk
  have w019127 : 0 ≤ Q.w048350 ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.w589432]) _
  have hb₁ : K₁ * Q.w048350 ^ K₁ * e ≤ K₁ * Q.w048350 ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w512847 _ (by linarith)) (by linarith)) he0
  have hs : w530770 Q.w079477 Q.w186325 ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + (K₂ + K₃) * Q.w048350 ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.w560302 with ha | ha
    · have h := h₂ w sc g c σ₀ w743383 w700772 N w340002 C cp p S Q ha
      have hb : K₂ * Q.w048350 ^ K₂ * e ≤ K₂ * Q.w048350 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w512847 _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.w048350 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) w019127) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ w743383 w700772 N w340002 C cp p S Q ha
      have hb : K₃ * Q.w048350 ^ K₃ * e ≤ K₃ * Q.w048350 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w512847 _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.w048350 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) w019127) he0
      nlinarith
  nlinarith

end w920300.v705012
