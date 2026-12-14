module
public import P.M18843
public import P.M45441
import P.M07387

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w366417 {x F : w560912 𝔏} (hx : x.v463997 = 0) (hF : F.v463997 = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.v885041 (a • F)) ≤
      a * (ρ * w225675 F ^ 2 + w530770 x F + w225675 x ^ 2 / (2 * ρ)) := by
  have hm := v.w136977
  have w694965 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have w167360 : (x ⊞₂ ρ • F).v463997 = 0 := by
    rw [w560912.w115079, w560912.w064075, hx, hF]; simp
  have haM : (a • F).v463997 = 0 := by rw [w560912.w064075, hF]; simp
  have hb := (le_abs_self _).trans (v.w459121 (x ⊞₂ ρ • F) (v.v885041 (a • F)))
  rw [v.w128974] at hb
  set Y := w225675 (x ⊞₂ ρ • F).w219048 with w850221
  set N := w225675 (a • F).w219048 with w902749
  have w597482 : 0 ≤ Y := w603083 _
  have w595136 : 0 ≤ N := w603083 _
  have hF0 : 0 ≤ w225675 F := w603083 _
  have w594193 : Y ^ 2 = w225675 x ^ 2 + (ρ : ℝ) ^ 2 * w225675 F ^ 2 + 2 * ρ * w530770 x F := by
    rw [w850221, w560912.w643623 hm, w167360, w909958, w889675, w659468]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * w225675 F) ^ 2 := by
    rw [w902749, w560912.w643623 hm, haM, w889675]; ring
  have haF : 0 ≤ (a : ℝ) * w225675 F := mul_nonneg a.2 hF0
  have hN : N = a * w225675 F := by
    nlinarith [sq_nonneg (N - a * w225675 F), sq_nonneg (N + a * w225675 F)]
  have key : Y * w225675 F ≤ Y ^ 2 / (2 * ρ) + ρ * w225675 F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * w225675 F), w694965]
  have heq : Y ^ 2 / (2 * ρ) + ρ * w225675 F ^ 2 / 2 = ρ * w225675 F ^ 2 + w530770 x F + w225675 x ^ 2 / (2 * ρ) := by
    rw [w594193]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.v885041 (a • F)) ≤ Y * N := hb
    _ = a * (Y * w225675 F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * w225675 F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem w784276 {F : w560912 𝔏} (hF : F.v463997 = 0) (ρ a : ℝ≥0) :
    a * ρ * w225675 F ^ 2 ≤ v.b (ρ • F) (v.v885041 (a • F)) := by
  have hm := v.w136977
  have h := (v.w429547 (ρ • F) (a • F)).1
  rw [w560912.w401340 hm, w335579, w206583, w560912.w064075, w560912.w064075, hF] at h
  nlinarith [h]

end w883580.Field.v690086.w456370
