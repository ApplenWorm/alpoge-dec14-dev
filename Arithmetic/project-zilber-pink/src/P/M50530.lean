import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M63569
import P.M96723
import P.M34696
import P.M55777
import P.M52487

namespace v648205
namespace Core

open Complex MeasureTheory

theorem w785022 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : w923874 F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (w262424 x 1 + w262424 x 0) - (a : ℂ) * ∑' k : ℕ, w262424 x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + 1)) - w413046 F (w262424 x) := by
  obtain ⟨hd, hgr, hz, -, hc, w463900⟩ := hF
  have hG : w638497 F := hgr
  have w795422 : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have w706694 : ∀ t : ℝ, LSeries c (2 + t * I) =
      w736482 m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [w463900 _ (by rw [w795422 t]; norm_num)]
    ring
  let w085608 : ℝ → ℂ := fun t => w262424 x (2 + t * I)
  let w586492 : ℝ → ℂ := fun t => w262424 x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => w262424 x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * w262424 x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * w262424 x (2 + t * I)
  let w450000 : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * w262424 x (2 + t * I)
  have w674330 : Integrable w586492 := v359570.w307097 x hx 0 (by norm_num)
  have w399631 : Integrable g1 := v359570.w307097 x hx 1 (by norm_num)
  have w514551 : Integrable w085608 := v359570.w199427 x hx
  have w532452 : Integrable h0 := v359570.w118118 x hx 0 (by norm_num)
  have w760360 : Integrable h1 := v359570.w118118 x hx 1 le_rfl
  have w852352 : Integrable w450000 := v359570.w971159 F hd hG hz x hx
  have v1 : ∫ t, w586492 t = 2 * Real.pi * w262424 x 0 := v359570.w979962 x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * w262424 x 1 := v359570.w979962 x hx 1 (by norm_num)
  have v3 : ∫ t, w085608 t = 0 := v359570.w985565 x hx
  have w490815 : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    v359570.w855670 x hx 0 (by norm_num)
  have w269817 : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    v359570.w855670 x hx 1 le_rfl
  have v6 : ∫ t, w450000 t = 2 * Real.pi * w413046 F (w262424 x) :=
    v359570.w235206 F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * w262424 x (2 + t * I) =
      (m : ℂ) * w586492 t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * w085608 t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - w450000 t := by
    intro t
    simp only [w085608, w586492, g1, h0, h1, w450000]
    rw [w706694 t]
    unfold w736482
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := v359570.w420438 c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have w630743 : Integrable (fun t => (m : ℂ) * w586492 t) := w674330.const_mul _
  have w367541 : Integrable (fun t => (m : ℂ) * g1 t) := w399631.const_mul _
  have w030712 : Integrable (fun t => ((Real.log Q : ℂ) / 2) * w085608 t) := w514551.const_mul _
  have w437510 : Integrable (fun t => (a : ℂ) * h0 t) := w532452.const_mul _
  have w908106 : Integrable (fun t => (b : ℂ) * h1 t) := w760360.const_mul _
  have w746044 : Integrable (fun t => (m : ℂ) * w586492 t + (m : ℂ) * g1 t) := w630743.add w367541
  have w837511 : Integrable (fun t => (m : ℂ) * w586492 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * w085608 t) := w746044.add w030712
  have w224117 : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := w437510.add w908106
  have w097935 : Integrable (fun t => (m : ℂ) * w586492 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * w085608 t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := w837511.add w224117
  rw [integral_sub w097935 w852352, integral_add w837511 w224117, integral_add w746044 w030712, integral_add w630743 w367541,
    integral_add w437510 w908106, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, w490815, w269817, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end v648205
