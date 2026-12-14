import Mathlib
import P.M65277

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w448051 {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => w634623 R w (δ w)) D := by
  have hsum : (fun w => w634623 R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma w809125 {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : w305501 D δ) (hind : w531691 u0 a)
    (w579418 : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * w634623 R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [w634623, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra w713276
  have hg : ∀ z ∈ D, w634623 R z (δ z) = 0 := by
    intro z w201816
    have w450980 : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro w000881
      apply w713276
      intro w hw
      have w165670 : δ =ᶠ[𝓝 z] 0 := w000881.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc w201816 w165670 hw
    by_contra w101753
    have hcont : ContinuousAt (fun w => w634623 R w (δ w)) z :=
      (w448051 R han.continuousOn).continuousAt (hD.mem_nhds w201816)
    obtain ⟨w, ⟨w252856, w731111⟩, w669210⟩ :=
      ((w450980.and_eventually (hcont.eventually_ne w101753)).and_eventually (hD.mem_nhds w201816)).exists
    exact w731111 ((mul_eq_zero.mp (hsplit w w669210)).resolve_left (pow_ne_zero _ w252856))
  apply hR
  apply hind
  filter_upwards [w579418] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, w634623, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma w175947 {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem w840169 : w966260 := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind w579418 => w809125 D δ a u0 hD hc han hN hind w579418,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v w573381 => w175947 (ha v w573381) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end w810138.w468798
