module
public import P.M38826
public import P.M16642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable (w : w178017)

theorem w818887 {sc : w816080} {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q b)
    (w173335 : w.w514595 sc w166199 a) (s : ℝ≥0) {Z X : w131897 → ZMod q} {U₀ : w131897 → ZMod w166199} (hZU : w369767 (v908891 Z U₀))
    (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (w169242 : v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) ≤ τ₀) :
    s * w081091 sc.n b a - 10000 * s * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      w530770 (J.Y X) (s • w173335.Y U₀ ⊞₂ s • w851296 w.A.tow058570 Z) := by
  rw [← w539883.w658576, w539883.w659468]
  have key := w.w256365 J w173335 hZU hX w242663 w169242
  have hφ : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.w126749.le hφ)
  calc (s : ℝ) * w081091 sc.n b a - 10000 * s * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (w081091 sc.n b a - 1000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * w530770 (J.Y X) (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) := mul_le_mul_of_nonneg_left key s.2

end w883580
