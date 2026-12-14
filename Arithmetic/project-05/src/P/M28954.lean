import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField IsDedekindDomain

namespace w676265

theorem w579556 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : w009707 G (c * x) (c * y) = c ^ q * w009707 G x y := by
  have w167635 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold w009707
  rw [w167635, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w473610 {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (w009707 G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (w009707 G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have w107972 : b ^ q * w009707 G a₁ μ = μ ^ q * w009707 G a b := by
    rw [← w579556 hG, ← w579556 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (w009707 G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (w009707 G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation w107972
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have w612032 : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ w612032]

end w676265

theorem w497479 : w676265 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold w708932
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (w676265.w473610 hG hb hμ h v)]

end w439130.w000119
