import Mathlib

namespace v648205.w838313.v821188

open Complex MeasureTheory

private lemma w524230 (k : ℤ) (x : ℝ) :
    x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ↔ ⌈x⌉ = k + 1 := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

private lemma w878238 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let box : (ι → ℤ) → Set (ι → ℝ) := fun k ↦ {x | ∀ i, x i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  have hm : ∀ k, MeasurableSet (box k) := by
    intro k
    have : box k = Set.univ.pi fun i ↦ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
      ext x; simp [box]
    rw [this]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc
  have hd : Pairwise (Function.onFun Disjoint box) := by
    intro k k' hkk'
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hkk'
    funext i
    have h1 := (w524230 (k i) (x i)).1 (hx i)
    have h2 := (w524230 (k' i) (x i)).1 (hx' i)
    omega
  have hU : (⋃ k, box k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
    rw [w524230]
    ring
  have H := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [hU, Measure.restrict_univ] at H
  convert H using 2 with k
  have hpre : (fun x : ι → ℝ ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' box k =
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [box, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply]
    constructor
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))).measurableEmbedding g (box k)

theorem w963383 {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) (P : UnitAddTorus ι → ℂ)
    (hP : ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)))
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff P n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
  classical
  set G : (ι → ℝ) → ℂ := fun u ↦ F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)
    with w281082
  have w568790 : Continuous G := by
    simp only [w281082]
    fun_prop
  have w784273 : ∀ u, ‖G u‖ = ‖F u‖ := by
    intro u
    simp only [w281082]
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have h1 : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num [Module.finrank_self])
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have w728137 : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) (fun _ ↦ h1)
  have hFi : Integrable F :=
    (w728137.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)
  have w498175 : Integrable G :=
    hFi.norm.mono' w568790.aestronglyMeasurable (ae_of_all _ fun u ↦ (w784273 u).le)
  have hper : ∀ (u : ι → ℝ) (k : ι → ℤ),
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    intro u k
    have : (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        -((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I +
          ((-(∑ i, n i * k i) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      push_cast
      ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hchar : ∀ x : ι → ℝ, UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) : ℂ) * I) := by
    intro x
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint : ∀ x : ι → ℝ, UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) •
      P (fun i ↦ (x i : UnitAddCircle)) = ∑' k : ι → ℤ, G (x + fun i ↦ (k i : ℝ)) := by
    intro x
    rw [hP, hchar, smul_eq_mul, ← tsum_mul_left]
    congr 1
    funext k
    simp only [w281082]
    rw [hper]
    ring
  rw [UnitAddTorus.mFourierCoeff_eq_integral P n 0]
  simp only [Pi.zero_apply, zero_add]
  refine (integral_congr_ae (ae_of_all _ hint)).trans ?_
  rw [← integral_tsum_of_summable_integral_norm]
  · exact (w878238 G w498175).tsum_eq
  · intro k
    exact (w498175.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
  · exact (w878238 (fun u ↦ ‖G u‖) w498175.norm).summable

end v648205.w838313.v821188
