import P.M54562
import P.M01621
import P.M63701
import P.M62650
import P.M72865
import P.M88585
import P.M51952
import P.M02258
import P.M93352
import P.M22145
import P.M97999
import P.M58553
import P.M17863

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w233010.w619976
open w357961
open w903466 v767560
namespace v622112
open w357961.v622112
variable {A : v746865} (d : v622112 A)
theorem _root_.w403962.w233010.w619976.w744899 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (w868153 :
    d.w755707 C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.w666657 C := by
  intro k E p hp
  exact ⟨v746865.w696187 E.tov999155 E.fin (w272062.v141600 ℚ hp),
      w272062.w694178 d E h₀ w868153 hC hp⟩


theorem _root_.w403962.w233010.w619976.w287720 {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.w666657 C :=
  w403962.w233010.w619976.w744899 d (h₀ := by norm_num)
      (w868153 := w403962.w233010.w619976.w677537 d
      (le_refl (90 : ℝ))) hC


theorem _root_.w403962.w233010.w619976.w347758 {C₀ C : ℝ} (hC₀ :
    d.w755707 C₀)
    (hC : C₀ + 96 ≤ C) : d.w002778 C := by
  intro k E h₀
  exact ⟨w645948.w099884 E, w645948.w398764 E, w645948.w752800 d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => w645948.w123694 d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.w403962.w233010.w619976.w336928 {C : ℝ} (hC : 90 + 96 ≤
    C) : d.w002778 C :=
  w403962.w233010.w619976.w347758 d (hC₀ :=
      w403962.w233010.w619976.w677537 d
      (le_refl (90 : ℝ))) hC


theorem _root_.w403962.w233010.w619976.w847137 {C₁ C₂ C₃ C : ℝ} (star :
    d.w719626 C₁)
    (hC₁ : 0 ≤ C₁) (w868153 : d.w234850 C₂) (hC₂ : 0 ≤ C₂) (w512983 : 0 ≤ C₃)
    (w495872 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.w152852 z → w904492.w327685 z R → 1 ≤ |x| →
      d.w921249 (v746865.w258429 z R) (w872344 x R) ≤ z.v463997 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.w246758 C := by
  intro a b c E R₀ R₁ ν ha hab add w073250 hR₀ hR₁
    fin range w581994 off
  have h : w339620.v817492 a b c E R₀ R₁ ν := ⟨ha, hab, add, w073250, hR₀, hR₁, fin, range, w581994, off⟩
  have w492462 := h.w492462
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have w719260 := w495872 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at w719260
  have above := h.v834982 d star
  have below := h.v746011 d w719260
  have sections := w868153 h.v395425 ν (2 * E.w492462) (by rw [h.w763974]; omega)
  simp only [w339620.v817492.v395425, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.w733565 ν (h.v395425.w915440 (2 * E.w492462)) at sections
  have m₁ := w339620.w549371 (m := 2 * E.w492462 + 2 * R₁) (n := E.w492462) (by omega) (by nlinarith)
  have m₂ := w339620.w549371 (m := 4 * R₀ + 3) (n := E.w492462) (by omega) (by nlinarith)
  have m₃ := w339620.w549371 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.w492462 + 2 * R₁)) (n := E.w492462)
      (by omega) (by nlinarith)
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
  have w778835 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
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


theorem _root_.w403962.w233010.w619976.w340071 {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.w246758 C :=
  w403962.w233010.w619976.w847137 d (star :=
      w403962.w233010.w619976.w050809 d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (w868153 := w403962.w233010.w619976.w590794 d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (w512983 := by norm_num)
    (w495872 := fun _ _ _ hfin hz hx => w529903.w224457 d hfin hz hx) hC

end v622112
end w403962.w233010.w619976
