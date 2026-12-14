module
public import P.M92514
public import P.M34779
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem v908000 {w989778 w201393 w191004 pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E w294459 w803620 : ℝ} (ν : w.v001272)
    (hA : w.IsRat w989778 R B) (hB : w.IsRat w201393 R B) (w767853 : w.w664959 ν w989778 ≤ w294459) (w109544 : w.w664959 ν w201393 ≤ w803620)
    (w143579 : dist w989778 w191004 ≤ E) (w600512 : dist w201393 pB ≤ E) (w436234 : Φ₁.v463997 = 0) (w518929 : Φ₂.v463997 = 0)
    (hΦ₁ : w.v090508 Φ₁ R B₁ δ) (hΦ₂ : w.v090508 Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.w809109 * R * Real.log (100 * R / δ)) ∧
      dist y ((w191004 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.w664959 ν y ≤ w294459 + w803620 + 2 * B₁ - w228578 ν Φ₁ - w228578 ν Φ₂ + 100 * w.w809109 * R * Real.log (100 * R / δ) +
        30 * δ * w.w606687 ν := by
  obtain ⟨v₁, hv₁, w472085, w697951⟩ :=
    w848870 w (S := R + R + 4) (E := δ + 8 * δ) hB w436234 hΦ₁ hδ hδ1 hR hR rfl rfl
  have w524492 : w.v090508 v₁ (2 * (R + R + 4)) (w.v319926 v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, w351747, w012498⟩ :=
    w848870 w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean w524492 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, w215061⟩ :=
    w848870 w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ w518929 hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.w809109 := lt_of_lt_of_le (by exact_mod_cast w.v598649) w.w284840
  set Λ := Real.log (100 * R / δ) with hΛ
  have w437587 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have w463900 : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.w809109 * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.w809109 * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (w463900 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.w809109 * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.w809109 * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (w463900 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.w809109 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.w809109 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (w463900 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.w809109 * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le w437587) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := w903466.w933315 v₂ Φ₂ (w191004 ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (w989778 ⊞₂ v₁) (w191004 ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := w903466.w933315 w989778 v₁ w191004 (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (w201393 ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := w903466.w933315 w201393 Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((w191004 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.w606687 ν := mul_nonneg hδ.le (w883580.Field.v690086.w874321 ν)
    have hd₁ : w.w664959 ν v₁ = w.v319926 v₁ - w228578 ν v₁ := rfl
    have k₁ := w697951 ν
    have k₂ := w012498 ν
    have k₃ := w215061 ν
    linarith

end w883580.Field.v690086.w456370
