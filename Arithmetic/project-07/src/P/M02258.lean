module

public import P.M51952
import P.M93352

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w102617 : ∀ᶠ C in atTop, d.w246758 C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.w873677.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, w868153, hC₂⟩ := (d.w154510.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, w512983, w495872⟩ := d.w224457
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add w073250 hR₀ hR₁
    fin range w581994 off
  have h : w339620.v817492 a b c E R₀ R₁ ν := ⟨ha, hab, add, w073250, hR₀, hR₁, fin, range, w581994, off⟩
  have w492462 := h.w492462
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have w719260 := w495872 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at w719260
  have above := h.v834982 d star
  have below := h.v746011 d w719260
  have sections := w868153 h.v395425 ν (2 * E.w492462) (by rw [h.w763974]; omega)
  simp only [w339620.v817492.v395425, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.w733565 ν (h.v395425.w915440 (2 * E.w492462)) at sections
  have m₁ := w339620.w549371 (m := 2 * E.w492462 + 2 * R₁) (n := E.w492462) (by omega) (by nlinarith)
  have m₂ := w339620.w549371 (m := 4 * R₀ + 3) (n := E.w492462) (by omega) (by nlinarith)
  have m₃ := w339620.w549371 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.w492462 + 2 * R₁)) (n := E.w492462) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.w492462 := by exact_mod_cast (by omega : R₀ ≤ E.w492462)
  have n₁ : (R₁ : ℝ) ≤ E.w492462 := by exact_mod_cast (by omega : R₁ ≤ E.w492462)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.w492462 : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have w778835 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * w894435 (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := w075866 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left w778835 hC₁
  have e₆ := mul_le_mul_of_nonneg_left w778835 hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end v622112
end w357961
