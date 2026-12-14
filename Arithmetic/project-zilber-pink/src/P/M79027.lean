import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M64436
import P.M01456
import P.M59294

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem w102938 {K : Type} [Field K] [NumberField K] (c : w043154 K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.v368909 s * c.w040367 s) s =
      Core.w736482 0 (nrRealPlaces K - c.w340140.card + nrComplexPlaces K)
        (c.w340140.card + nrComplexPlaces K) 1 s - LSeries c.v471415 s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have w327731 : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have w725769 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (w327731 h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have w990265 : (fun s => c.v368909 s * c.w040367 s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.w340140.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.w340140.card + nrComplexPlaces K)) * c.w040367 s := by
    funext z
    rw [w267509]
  rw [w990265]
  have n746359 := pow_ne_zero (nrRealPlaces K - c.w340140.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have w523663 := pow_ne_zero (c.w340140.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (w327731 h0).pow (nrRealPlaces K - c.w340140.card + nrComplexPlaces K)
  have w187344 := w725769.pow (c.w340140.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.w340140.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.w340140.card + nrComplexPlaces K))
      (g := c.w040367) s (mul_ne_zero n746359 w523663) (w043154.w638810 c hs) (dA.mul w187344)
      (w043154.w490336 c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.w340140.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.w340140.card + nrComplexPlaces K))
      s n746359 w523663 dA w187344, logDeriv_fun_pow (w327731 h0), logDeriv_fun_pow w725769]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.w040367 s = -LSeries c.v471415 s := by
    rw [logDeriv_apply, ← w043154.w213819 c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.w736482, sub_eq_add_neg]

end

end w636409
end v648205
