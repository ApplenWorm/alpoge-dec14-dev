import Mathlib
import P.M65216
import P.M81140

namespace v648205.w838313.v821188

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w703416 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ) (hg : Integrable g)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, v137121 K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * v137121 K x₀ β : ℝ) : ℂ) * I) * w099316 K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  have w790286 : ∀ t, φ t = ∑ i, t i • e i := fun t => e.equivFun_symm_apply t
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  have w830779 : (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change φ (Pi.single i 1) = e i
    rw [w790286]
    simp [Pi.single_apply]
  have w428092 : Measure.map φ volume = e.addHaar := by
    rw [hvol, Module.Basis.map_addHaar, w830779]
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have hc0 : c ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero e
  have w072857 : c ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne
  have huniq : (volume : Measure (mixedSpace K)) = c • e.addHaar := by
    rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume),
      Module.Basis.addHaar_def, ← Module.Basis.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume e.parallelepiped
  have h3 : Measure.map φ volume = c⁻¹ • (volume : Measure (mixedSpace K)) := by
    rw [w428092, huniq, smul_smul, ENNReal.inv_mul_cancel hc0 w072857, one_smul]
  let G : mixedSpace K → ℂ := fun w =>
    g w * exp (-((2 * Real.pi * (v137121 K w β - v137121 K x₀ β) : ℝ) : ℂ) * I)
  have w167635 : ∀ t : ι → ℝ,
      v137121 K (x₀ + ∑ i, t i • e i) β - v137121 K x₀ β = ∑ i, (k i : ℝ) * t i := by
    intro t
    rw [w142223, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hβ i, mul_comm]
  have h1 : ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ∫ t : ι → ℝ, G (x₀ + φ t) := by
    congr 1
    funext t
    simp only [G, w790286]
    rw [w167635 t]
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv (fun z => G (x₀ + z))).symm
  have hG : ∫ w, G w = exp (((2 * Real.pi * v137121 K x₀ β : ℝ) : ℂ) * I) * w099316 K g β := by
    rw [w099316, ← integral_const_mul]
    congr 1
    funext w
    simp only [G]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, h2, h3, integral_smul_measure, integral_add_left_eq_self (fun z => G z) x₀, hG,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]

end v648205.w838313.v821188
