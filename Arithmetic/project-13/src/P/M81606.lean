import P.M99587
import P.M14609

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w240044

theorem w729693 (ℓ w336998 : Nat.Primes) :
    |(if w336998 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log w336998 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end w240044

theorem w911700 (merge : w665351) (sup : w461137.w760073) : w240044 := by
  classical
  intro A y z δ R hδ w971534 w001209 hy hz ℓ n hn
  have hy' := (hy.w336688 (le_max_left R δ)).w793731 hδ
  have hz' := (hz.w336688 (le_max_left R δ)).w793731 hδ
  have h := merge A hδ (le_max_right R δ) w971534 w001209 (hy.w336688 (le_max_left R δ))
    (hz.w336688 (le_max_left R δ)) (fun S => A.B.w689796 ℓ S n) (w867879.w740316 A ℓ n)
    (fun w336998 => if w336998 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (w240044.w729693 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := w867879.w349116 A ℓ hn
  rw [w867879.w378804 A ℓ w971534.1 hn, w867879.w378804 A ℓ w001209.1 hn,
    w867879.w378804 A ℓ (w971534.box w001209).1 hn,
    hy'.w266065 hδ (fun S => A.B.w689796 ℓ S n) (w867879.w740316 A ℓ n) top le_rfl,
    hz'.w266065 hδ (fun S => A.B.w689796 ℓ S n) (w867879.w740316 A ℓ n) top le_rfl,
    (hy'.box hδ hz').w266065 hδ (fun S => A.B.w689796 ℓ S n) (w867879.w740316 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end w439130.w906888.v602443.w232644
