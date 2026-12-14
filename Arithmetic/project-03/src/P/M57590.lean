import P.M23353
import P.M64730

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

open MeasureTheory

theorem w398701 : w499526 := by
  refine fun g M => (w811154 g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (w358264 M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (w093723 τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * w358264 M τ.1 G z = 0 := by simpa [w358264] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w865013, w124021, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end w595962
