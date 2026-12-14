module
public import P.M92537
public import P.M17797
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w818912 {X : w131897 → Bool} (hX : Loc X) {p : ℝ} (hp : v780494 (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have w190203 : 0 ≤ v780494 (fun o => X o = true) := w063112.w814336 _
  have hp0 : 0 ≤ p := w190203.trans hp
  have hf := w304879 hX false
  have hcg : (v780494 fun ω => X ω ≠ false) = v780494 (fun o => X o = true) := w063112.w262259 fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (v780494 fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w190203, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have w667311 := Real.log_two_lt_d9
  have w209183 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have w832169 : 0 < 1 - p := by linarith
  have w427748 : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self w832169.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have w423175 : (v780494 fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp w209183.le, mul_le_mul_of_nonneg_left w667311.le hp0]
  linarith

end w920300.v307400.w761928.w297494
