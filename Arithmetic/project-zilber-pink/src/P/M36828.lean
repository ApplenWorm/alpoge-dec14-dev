import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M79140
import P.M42287
import P.M47694

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma w683810 (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma w831973 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (w284053 K A s - 1) *
      (w252402 A y * w745677 A a (fun v ↦ Real.exp τ * w894021 y v))) =
      w671936 A s a (fun v ↦ τ + w984611 y v) := by
  have w713276 : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero w713276, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + w984611 y v : ℝ) : ℂ) =
      w284053 K A s * τ + ∑ w ∈ A, ((w984611 y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, w683810]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (w984611 y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * w984611 y v : ℝ) = 0 :=
        w922661 y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (w984611 y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (w984611 y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (w984611 y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold w284053
    ring
  unfold w671936 w252402 w745677
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (w284053 K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((w894021 y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (w984611 y x : ℂ)) := by
    intro x
    rw [w894021, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (w284053 K A s - 1)) = cexp (w284053 K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def w484476 (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma w047414 : Measurable w484476 :=
  Real.measurable_exp.real_toNNReal

private lemma w826006 :
    (volume.withDensity (fun τ ↦ (w484476 τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have w102701 : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [w102701, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [w484476, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma w092217 : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma w997048 :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (w484476 p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← w826006, ← prod_withDensity_left (w047414.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (w484476 τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem w590431 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A s * w194233 A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, w107972⟩ := w886816 A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ w484476 p.1) :=
    w047414.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    w092217.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, w484476 p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (w284053 K A s - 1) * (w252402 A p.2 * w745677 A a
        (fun v ↦ Real.exp p.1 * w894021 p.2 v))) =
      w671936 A s a (fun v ↦ p.1 + w984611 p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, w484476, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact w831973 A s a p.1 p.2
  rw [w997048]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((w463618 _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, w484476 p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (w284053 K A s - 1) * (w252402 A q.2 * w745677 A a
          (fun v ↦ q.1 * w894021 q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, w671936 A s a (fun v ↦ p.1 + w984611 p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, w535737, w107972]
    push_cast
    rw [inv_pow]
    field_simp

end w838313

end v648205
