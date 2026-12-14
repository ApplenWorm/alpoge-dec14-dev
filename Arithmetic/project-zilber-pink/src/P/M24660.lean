module
public import P.M89921
public import P.M38157
public import P.M19347
public import P.M50574

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w818887 {sc : w816080} {β : L ≃ₐ[ℚ] L} {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q b) (hc : w.w809109 ≤ sc.T) (w173335 : w.w514595 sc β w166199 a) (s : ℝ≥0) {Z X : w131897 → w778835 w.D q}
    {U₀ : w131897 → w778835 w.D w166199} (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (w169242 : v780494 (fun o => w.w623945 β X o ≠ w.w623945 β Z o + w.w623945 β U₀ o) ≤ τ₀) :
    s * w081091 sc.n b a - 10000 * s * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      w530770 (J.Y X) (s • w173335.Y U₀ ⊞₂ s • w851296 w.W Z) := by
  rw [← w539883.w658576, w539883.w659468]
  have key := w.w256365 J hc w173335 hZU hX w242663 w169242
  have hφ : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.w126749.le hφ)
  calc (s : ℝ) * w081091 sc.n b a - 10000 * s * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (w081091 sc.n b a - 1000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * w530770 (J.Y X) (w173335.Y U₀ ⊞₂ w851296 w.W Z) := mul_le_mul_of_nonneg_left key s.2

end w883580.Field.v690086
